module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA261680.isBinaryPalindrome
  Lean.logInfo m!"OeisA261680.isBinaryPalindrome : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA261680.a
  Lean.logInfo m!"OeisA261680.a : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `OeisA261680.conjecture
  Lean.logInfo m!"OeisA261680.conjecture : {info.type}"
