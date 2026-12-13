/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for standalone verification by Markus Pattung in 2026.
The upstream material is licensed under Apache 2.0. See LICENSE-APACHE and NOTICE.
-/
module

public import Mathlib
meta import Lean

@[expose] public section

set_option linter.unusedVariables false

/-!
# Independently elaborated reference propositions

The reference imports only Mathlib. Each declaration below is a proposition,
so the statement comparison requires no assumption of its truth.
-/

namespace OeisA261680

def isBinaryPalindrome (k : ℕ) : Bool :=
  (Nat.digits 2 k).reverse == Nat.digits 2 k

def a (n : ℕ) : ℕ :=
  ∑ u ∈ Finset.range (n + 1),
    ∑ v ∈ Finset.range (n - u + 1),
      ∑ w ∈ Finset.range (n - (u + v) + 1),
        let x := n - (u + v + w)
        if isBinaryPalindrome u &&
           isBinaryPalindrome v &&
           isBinaryPalindrome w &&
           isBinaryPalindrome x
        then 1 else 0

def referenceClaim1 : Prop :=
  ∀ (n : ℕ),
    0 < a n

end OeisA261680

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA261680.isBinaryPalindrome
  Lean.logInfo m!"OeisA261680.isBinaryPalindrome : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA261680.a
  Lean.logInfo m!"OeisA261680.a : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `OeisA261680.referenceClaim1
  Lean.logInfo m!"OeisA261680.conjecture : {info.value}"
