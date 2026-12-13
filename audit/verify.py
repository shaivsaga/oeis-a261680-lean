"""Check the source project, then pass its actual exports to Lake Comparator."""
from pathlib import Path
import difflib
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time

root = Path(__file__).resolve().parents[1]
os.chdir(root)
out = Path(sys.argv[1] if len(sys.argv) > 1 else ".lake/verification").resolve()
out.mkdir(parents=True, exist_ok=True)
if any(out.iterdir()):
    raise SystemExit("Choose an empty receipt directory.")
cfg = json.loads(Path("comparator.json").read_text())
modules = ("Challenge", "Solution")
standard = ["propext", "Classical.choice", "Quot.sound"]
kernels = {"con-ron": ["con-ron"], "nanoda": ["nanoda_bin"]}
if (cfg["challenge_module"], cfg["solution_module"]) != modules:
    raise SystemExit("Unexpected Comparator modules")
if set(cfg) != {"challenge_module", "solution_module", "theorem_names", "definition_names", "permitted_axioms"}:
    raise SystemExit("Unexpected Comparator fields")
if cfg["permitted_axioms"] != standard or cfg["definition_names"] != []:
    raise SystemExit("Unexpected Comparator trust settings")
defs = json.loads(Path("audit/source.json").read_text())["definitions"]
names = cfg["theorem_names"] + defs
if not cfg["theorem_names"] or not all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_.]*", n) for n in names):
    raise SystemExit("Invalid verification targets")
version = Path("lean-toolchain").read_text().strip().split(":v")[-1]
if version not in {"4.33.1", "4.35.0"}:
    raise SystemExit("Unexpected toolchain")
bin_dir = Path(os.environ.get("COMPARATOR_BIN", str(
    Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin"))).resolve(strict=True)
exporter = (Path(os.environ["LEAN4EXPORT"]) if version == "4.33.1" else bin_dir / "leanexport").resolve(strict=True)
env = dict(os.environ, LEAN_ABORT_ON_PANIC="1", NO_COLOR="1")
judge_env = dict(env, PATH=str(bin_dir) + os.pathsep + env["PATH"])
for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME", "ELAN_TOOLCHAIN"):
    judge_env.pop(key, None)

def sha(p):
    with p.open("rb") as stream:
        digest = hashlib.sha256()
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
        return digest.hexdigest()

def inputs():
    files = [p for p in root.iterdir() if p.is_file()] + list(Path("audit").glob("*"))
    return {str(p.resolve().relative_to(root)): sha(p) for p in sorted(files) if p.is_file()}

initial = inputs()
for p in [*root.glob("*.lean"), *root.glob("audit/*.lean")]:
    if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|trustCompiler)\b", p.read_text()):
        raise SystemExit("Disallowed construct in " + p.name)
(out / "inputs.json").write_text(json.dumps(initial, sort_keys=True, indent=2) + "\n")
sensitive = re.compile(r"(?i)bearer\s|authorization\s*[:=]|cookie\s*:|password\s*[:=]|"
                       r"[a-z0-9._%+-]+@[a-z0-9.-]+\.[a-z]{2,}|[?&](?:sig|token|key|secret)=|"
                       r"(?:gh[pousr]_|github_pat_|sk-)[\w-]{8,}|/subscriptions/|https?://\S*[@?]")

def record(message):
    stamp = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    print(stamp, message, flush=True)
    with (out / "status.txt").open("a") as f:
        print(stamp, message, file=f)

def run(log, *args, judge=False, binary_output=None):
    record("start " + log)
    target = out / log
    begin = time.monotonic()
    with target.open("wb") as f:
        with subprocess.Popen(args, env=judge_env if judge else env,
                              stdout=subprocess.PIPE if binary_output is None else binary_output,
                              stderr=subprocess.STDOUT if binary_output is None else subprocess.PIPE) as proc:
            for line in (proc.stdout if binary_output is None else proc.stderr):
                if sensitive.search(line.decode("utf-8", "replace")):
                    line = b"[sensitive diagnostic withheld]\n"
                f.write(line)
            rc = proc.wait()
    record(f"{log} exit={rc} elapsed={time.monotonic() - begin:.2f}s")
    text = target.read_text(errors="replace")
    if rc:
        print(text[-16000:], flush=True)
        raise SystemExit(rc)
    if "[sensitive diagnostic withheld]" in text and log.endswith(".pp.all"):
        raise SystemExit("Incomplete statement dump")
    return text

if ("version " + version) not in run("lean-version.txt", "lean", "--version"):
    raise SystemExit("Project toolchain mismatch")
if "4.35.0" not in run("judge-version.txt", str(bin_dir / "lean"), "--version", judge=True):
    raise SystemExit("Use the v4.35.0 Comparator")
for module in modules:
    log = run(module + ".build.log", "lake", "build", module)
    if re.search(r"declaration uses .sorry.|Lean\.ofReduceBool", log):
        raise SystemExit("Untrusted declaration")
axioms = {}
for module in modules:
    raw = run(module + ".axioms.txt", "lake", "env", "lean", "audit/" + module + "Axioms.lean")
    axioms[module] = {}
    for name in names:
        match = re.search("'" + re.escape(name) + r"'\s+(?:does not depend on any axioms|"
                          r"depends on axioms:\s*\[([^\]]*)\])", raw)
        if not match:
            raise SystemExit("Missing axiom report for " + name)
        used = [x.strip() for x in (match.group(1) or "").split(",") if x.strip()]
        if not set(used) <= set(standard):
            raise SystemExit("Unexpected axiom for " + name)
        axioms[module][name] = used
(out / "axioms.json").write_text(json.dumps(axioms, indent=2) + "\n")
dumps = {}
for module in ("Reference", *modules):
    path = "audit/" + module + ("" if module == "Reference" else "Type") + ".lean"
    data = run(module + ".pp.all", "lake", "env", "lean", path)
    if not all(n + " : " in data for n in names):
        raise SystemExit("Missing name in " + module + " statement dump")
    dumps[module] = data.splitlines(keepends=True)
diff = "".join(line for m in modules for line in
               difflib.unified_diff(dumps["Reference"], dumps[m], "Reference", m))
(out / "pp.all.diff").write_text(diff)
if diff:
    print(diff[:4000])
    raise SystemExit("Statement or definition mismatch")
record("Reference, Challenge and Solution agree")
# The lists below are Lake v4.35.0's builtinTargets and primitiveTargets.
targets = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] + cfg["theorem_names"] + standard + [
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq",
    "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
    "optParam", "autoParam", "semiOutParam", "outParam"] + cfg["definition_names"]
evidence = {"targets": targets, "exporter_sha256": sha(exporter), "comparator_sha256": sha(bin_dir / "lake")}
with tempfile.TemporaryDirectory(prefix="verification-", dir=root / ".lake") as temp:
    exports = {}
    for module in modules:
        path = Path(temp) / (module + ".ndjson")
        with path.open("wb") as f:
            run(module + ".export.log", "lake", "env", str(exporter), module, "--",
                *targets, binary_output=f)
        with path.open("rb") as f:
            meta = json.loads(f.readline())["meta"]
        if meta["lean"]["version"] != version or meta["format"]["version"] != "3.1.0":
            raise SystemExit("Unexpected export format or compiler")
        evidence[module] = {"sha256": sha(path), "size": path.stat().st_size, "meta": meta}
        exports[module] = str(path)
    (out / "exports.json").write_text(json.dumps(evidence, indent=2) + "\n")
    runtime = out / "kernel-config.json"
    runtime.write_text(json.dumps(dict(cfg, external_kernels=kernels), indent=2) + "\n")
    # First use the registry configuration verbatim apart from the additional
    # checkers. The upstream pin predates the integrated Comparator, so only
    # that project needs the official from-export interface.
    args = ["--config", str(runtime)]
    if version == "4.33.1":
        args += ["--challenge-from-export", exports["Challenge"],
                 "--solution-from-export", exports["Solution"]]
    log = run("comparator.log", str(bin_dir / "lake"), "comparator", *args, judge=True)
    for label in ("con-ron", "nanoda", "Lean default"):
        verdict = label + " kernel accepts the solution"
        if verdict not in log:
            raise SystemExit("Missing kernel acceptance for " + label)
        record(verdict)
    if "Your solution is okay!" not in log:
        raise SystemExit("Missing Comparator acceptance")
if initial != inputs():
    raise SystemExit("Input files changed during verification")
record("PASS")
