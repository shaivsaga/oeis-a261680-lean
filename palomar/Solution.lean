/-
Copyright 2026 The Formal Conjectures Authors.
Adapted for standalone verification by Markus Pattung in 2026.
The upstream material is licensed under Apache 2.0. See LICENSE-APACHE and NOTICE.
-/
module

public import Palindromes

/-!
# OEIS A261680. Every natural number is a sum of four binary palindromes

The solution applies the supporting results to the stated targets.
-/

public section

namespace OeisA261680

theorem conjecture (n : ℕ) : 0 < a n := by
  exact positive n

end OeisA261680
