/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung. Original proofs under the MIT license.
Adapted from Formal Conjectures for standalone verification.
The upstream material is licensed under Apache 2.0. See LICENSE-APACHE and NOTICE.
-/
module

public import Mathlib

/-!
# Four binary palindromes

Rajasekaran, Shallit and Smith proved the four-palindrome theorem in
[Sums of Palindromes: an Approach via Nested-Word Automata](https://arxiv.org/abs/1706.10206).
Here we build three palindromes for every positive odd number. The even
case costs one extra summand.

The key fact is a simultaneous interval bound for two weighted sums of
padded palindromes. With `H = 2^(n+1)`, both `2A + B + C` and `4A + B + C`
cover the interval from `H - 4` to `4H - 2` for `n ≥ 3`. The widths of `B` and `C`
are `n + 2` and `n + 1`. The width of `A` is `n + 1` or `n` respectively.
Adding a pair of bits to each word multiplies `H` by four. Just five choices
of the three outer bits suffice for the induction. The final step puts a
one at each end of each summand to ensure genuine binary expansions.
-/

public section

namespace OeisA261680

@[expose] def isBinaryPalindrome (k : ℕ) : Bool :=
  (Nat.digits 2 k).reverse == Nat.digits 2 k

@[expose] def a (n : ℕ) : ℕ :=
  ∑ u ∈ Finset.range (n + 1),
    ∑ v ∈ Finset.range (n - u + 1),
      ∑ w ∈ Finset.range (n - (u + v) + 1),
        let x := n - (u + v + w)
        if isBinaryPalindrome u &&
           isBinaryPalindrome v &&
           isBinaryPalindrome w &&
           isBinaryPalindrome x
        then 1 else 0

/-- Zero padding is allowed inside a palindrome of a specified width. -/
private def Padded (width x : ℕ) : Prop :=
  ∃ l : List ℕ, l.length = width ∧ l.reverse = l ∧
    (∀ d ∈ l, d < 2) ∧ Nat.ofDigits 2 l = x

/-- Surround a word of width `n` and value `x` with the same digit `e`. -/
private def frame (n x e : ℕ) : ℕ :=
  2 * x + e * (1 + 2 ^ (n + 1))

private theorem frame_value (l : List ℕ) (e : ℕ) :
    Nat.ofDigits 2 ((e :: l) ++ [e]) = frame l.length (Nat.ofDigits 2 l) e := by
  rw [Nat.ofDigits_append, Nat.ofDigits_cons, List.length_cons, Nat.ofDigits_singleton]
  unfold frame
  ring

private theorem frame_bits {l : List ℕ} {e : ℕ}
    (h : ∀ d ∈ l, d < 2) (he : e < 2) :
    ∀ d ∈ ((e :: l) ++ [e]), d < 2 := by
  intro d hd
  rcases List.mem_append.mp hd with h₁ | h₂
  · rcases List.mem_cons.mp h₁ with rfl | h₃
    · exact he
    · exact h _ h₃
  · obtain rfl := List.mem_singleton.mp h₂
    exact he

private theorem enclose {n x e : ℕ} (hx : Padded n x) (he : e < 2) :
    Padded (n + 2) (frame n x e) := by
  obtain ⟨l, rfl, hr, hb, rfl⟩ := hx
  exact ⟨(e :: l) ++ [e], by simp, by simp [hr], frame_bits hb he, frame_value l e⟩

private theorem leading_one {n x : ℕ} (hx : Padded n x) :
    isBinaryPalindrome (frame n x 1) = true := by
  obtain ⟨l, rfl, hr, hb, rfl⟩ := hx
  have last : ∀ h : ((1 :: l) ++ [1]) ≠ [], ((1 :: l) ++ [1]).getLast h ≠ 0 := by
    intro h
    rw [List.getLast_append_of_ne_nil h (by simp)]
    simp
  unfold isBinaryPalindrome
  rw [← frame_value l 1, Nat.digits_ofDigits 2 (by decide) _
    (frame_bits hb (by decide : 1 < 2)) last]
  simp [hr]

private theorem pal_zero : isBinaryPalindrome 0 = true := by
  simp [isBinaryPalindrome]

private theorem pal_one : isBinaryPalindrome 1 = true := by
  simp [isBinaryPalindrome, Nat.digits_of_lt 2 1 (by decide) (by decide)]

/-- Read the low bits of `k` from the outside in and reflect them. -/
private def mirror : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, k => k % 2
  | n + 2, k => frame n (mirror n (k / 2)) (k % 2)

private theorem mirror_padded (n k : ℕ) : Padded n (mirror n k) := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => exact ⟨[], rfl, rfl, by simp, rfl⟩
  | one =>
    refine ⟨[k % 2], rfl, by simp, ?_, by simp [mirror]⟩
    simpa using Nat.mod_lt k (by decide : 0 < 2)
  | more n ih _ =>
    rw [mirror]
    exact enclose (ih (k / 2)) (Nat.mod_lt k (by decide : 0 < 2))

/-! ## Finite certificates -/

/-- An entry gives a witness code for the current index. The last index
must equal the exclusive bound, so a missing tail cannot pass the test. -/
private def tableCheck (value target : ℕ → ℕ) (top : ℕ) : ℕ → List ℕ → Bool
  | i, [] => i == top
  | i, k :: ks => (value k == target i) && tableCheck value target top (i + 1) ks

private theorem table_sound {value target : ℕ → ℕ} {top start : ℕ} {ks : List ℕ}
    (hc : tableCheck value target top start ks = true) :
    ∀ i, start ≤ i → i < top → ∃ k, value k = target i := by
  induction ks generalizing start with
  | nil =>
    simp only [tableCheck, beq_iff_eq] at hc
    intro i hi ht
    omega
  | cons k ks ih =>
    simp only [tableCheck, Bool.and_eq_true, beq_iff_eq] at hc
    intro i hi ht
    rcases eq_or_lt_of_le hi with h | h
    · exact ⟨k, hc.1.trans (congrArg target h)⟩
    · exact @ih (start + 1) hc.2 i h ht

private def extra (f : ℕ) : ℕ := if f = 2 then 1 else 0

private def Fits (n f x : ℕ) : Prop :=
  ∃ A B C : ℕ, Padded (n + extra f) A ∧ Padded (n + 2) B ∧
    Padded (n + 1) C ∧ f * A + B + C = x

private def Covers (n f : ℕ) : Prop :=
  ∀ x : ℕ, 2 ^ (n + 1) ≤ x + 4 → x + 2 ≤ 4 * 2 ^ (n + 1) → Fits n f x

/-- Each of the three half-words in the two base widths fits in three bits. -/
private def baseValue (n f k : ℕ) : ℕ :=
  f * mirror (n + extra f) (k / 64) + mirror (n + 2) (k / 8 % 8) +
    mirror (n + 1) (k % 8)

private theorem base_of_table (n f : ℕ) (ks : List ℕ)
    (hc : tableCheck (baseValue n f) id (4 * 2 ^ (n + 1) - 1) (2 ^ (n + 1) - 4) ks = true) :
    Covers n f := by
  intro x hl hu
  obtain ⟨k, hk⟩ := table_sound hc x (by omega) (by omega)
  exact ⟨_, _, _, mirror_padded _ (k / 64), mirror_padded _ (k / 8 % 8),
    mirror_padded _ (k % 8), hk⟩

set_option maxHeartbeats 1200000 in
private theorem base_three (f : ℕ) (hf : f = 2 ∨ f = 4) : Covers 3 f := by
  rcases hf with rfl | rfl
  · exact base_of_table 3 2
      [ 128, 33, 48, 3, 18, 8, 64, 17, 50, 40, 96, 10, 66, 19,
        9, 24, 80, 51, 41, 56, 11, 26, 82, 72, 25, 58, 114, 104,
        57, 74, 27, 83, 73, 88, 59, 115, 105, 120, 75, 90, 185, 202,
        89, 122, 201, 216, 121, 243, 91, 248, 203 ]
      (by decide +kernel)
  · exact base_of_table 3 4
      [ 160, 33, 48, 3, 18, 8, 144, 17, 50, 40, 176, 10, 96, 19,
        9, 24, 178, 51, 41, 56, 11, 26, 112, 67, 25, 58, 169, 81,
        57, 104, 27, 74, 153, 83, 59, 88, 185, 115, 105, 120, 75, 90,
        187, 216, 89, 122, 233, 248, 121, 218, 91 ]
      (by decide +kernel)

set_option maxHeartbeats 1200000 in
private theorem base_four (f : ℕ) (hf : f = 2 ∨ f = 4) : Covers 4 f := by
  rcases hf with rfl | rfl
  · exact base_of_table 4 2
      [ 18, 33, 48, 7, 22, 8, 52, 17, 164, 12, 68, 21, 50, 133,
        148, 10, 54, 19, 96, 14, 70, 23, 9, 24, 80, 136, 13, 28,
        84, 51, 196, 46, 11, 26, 41, 56, 15, 30, 45, 60, 25, 81,
        137, 76, 29, 58, 114, 156, 47, 62, 27, 83, 57, 78, 31, 87,
        61, 88, 173, 188, 77, 92, 59, 115, 157, 110, 63, 90, 105, 120,
        79, 94, 109, 124, 89, 215, 189, 216, 93, 122, 205, 220, 111, 126,
        91, 238, 121, 218, 95, 248, 125, 222, 237, 252, 217, 474, 123, 504,
        221 ]
      (by decide +kernel)
  · exact base_of_table 4 4
      [ 18, 33, 48, 7, 22, 8, 52, 17, 64, 12, 134, 21, 50, 129,
        144, 10, 54, 19, 66, 14, 96, 23, 9, 24, 100, 65, 13, 28,
        150, 51, 84, 46, 11, 26, 41, 56, 15, 30, 45, 60, 25, 72,
        116, 81, 29, 58, 137, 85, 47, 62, 27, 74, 57, 83, 31, 78,
        61, 87, 73, 88, 143, 158, 59, 92, 153, 115, 63, 110, 75, 90,
        105, 120, 79, 94, 109, 124, 89, 211, 159, 206, 93, 122, 201, 216,
        111, 126, 91, 220, 121, 243, 95, 238, 125, 218, 233, 248, 207, 222,
        123 ]
      (by decide +kernel)

/-! ## The interval induction -/

private theorem grow {n f x e b c : ℕ} (hf : f = 2 ∨ f = 4) (hx : Fits n f x)
    (he : e < 2) (hb : b < 2) (hc : c < 2) :
    Fits (n + 2) f (2 * x + (e * (f + 4 * 2 ^ (n + 1)) +
      b * (1 + 4 * 2 ^ (n + 1)) + c * (1 + 2 * 2 ^ (n + 1)))) := by
  obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := hx
  refine ⟨frame (n + extra f) A e, _, _, ?_, enclose hB hb, enclose hC hc, ?_⟩
  · rw [show n + 2 + extra f = n + extra f + 2 by omega]
    exact enclose hA he
  · rcases hf with rfl | rfl <;> norm_num [frame, extra, pow_add] <;> ring

/-- The image of a full interval under `y ↦ 2 * y + d` consists of
the numbers of parity `d` between the two transformed endpoints. -/
private theorem offset {H x d : ℕ} (hH : 4 ≤ H)
    (hl : 2 * H + d ≤ x + 8) (hu : x + 4 ≤ 8 * H + d) (hp : x % 2 = d % 2) :
    ∃ y, H ≤ y + 4 ∧ y + 2 ≤ 4 * H ∧ 2 * y + d = x := by
  refine ⟨(x - d) / 2, ?_, ?_, ?_⟩ <;> omega

private theorem scale_bound {n : ℕ} (hn : 3 ≤ n) : 4 ≤ 2 ^ (n + 1) := by
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n + 1 by omega)

set_option maxHeartbeats 1200000 in
private theorem advance {n f : ℕ} (hf : f = 2 ∨ f = 4) (hn : 3 ≤ n)
    (ih : Covers n f) : Covers (n + 2) f := by
  intro x hl hu
  let H := 2 ^ (n + 1)
  have hH : 4 ≤ H := scale_bound hn
  have scale : (2 : ℕ) ^ (n + 2 + 1) = 4 * H := by
    simp only [H, pow_add]
    ring
  rw [scale] at hl hu
  have useBits (e b c : ℕ) (he : e < 2) (hb : b < 2) (hc : c < 2) :
      let d := e * (f + 4 * H) + b * (1 + 4 * H) + c * (1 + 2 * H)
      2 * H + d ≤ x + 8 → x + 4 ≤ 8 * H + d → x % 2 = d % 2 → Fits (n + 2) f x := by
    intro d hlo hup hpar
    obtain ⟨y, hy₁, hy₂, hy⟩ := offset hH hlo hup hpar
    rw [← hy]
    exact grow hf (ih y hy₁ hy₂) he hb hc
  by_cases even : x % 2 = 0
  · by_cases small : x + 4 ≤ 8 * H
    · apply useBits 0 0 0 <;> norm_num <;> omega
    by_cases middle : x + 2 ≤ 14 * H
    · apply useBits 0 1 1 <;> norm_num <;> omega
    · apply useBits 1 1 1 <;> norm_num <;> omega
  · by_cases small : x + 3 ≤ 10 * H
    · apply useBits 0 0 1 <;> norm_num <;> omega
    · apply useBits 1 1 0 <;> norm_num <;> omega

private theorem covers_all (n f : ℕ) (hn : 3 ≤ n) (hf : f = 2 ∨ f = 4) :
    Covers n f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h₃ : n = 3
    · subst n
      exact base_three f hf
    by_cases h₄ : n = 4
    · subst n
      exact base_four f hf
    have h : 3 ≤ n - 2 := by omega
    have hs := advance hf h (ih (n - 2) (by omega) h)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at hs
    exact hs

/-! ## The outermost digits -/

private def Triple (z : ℕ) : Prop :=
  ∃ u v w : ℕ, isBinaryPalindrome u = true ∧ isBinaryPalindrome v = true ∧
    isBinaryPalindrome w = true ∧ u + v + w = z

private theorem finish_two {n x e : ℕ} (hx : Fits n 2 x) (he : e < 2) :
    Triple (2 * x + (14 * 2 ^ (n + 1) + 3 + e * (2 + 4 * 2 ^ (n + 1)))) := by
  obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := hx
  refine ⟨_, _, _, leading_one (enclose hA he), leading_one hB, leading_one hC, ?_⟩
  norm_num [frame, extra, pow_add] <;> ring

private theorem finish_four {n x e : ℕ} (hx : Fits n 4 x) (he : e < 2) :
    Triple (2 * x + (22 * 2 ^ (n + 1) + 3 + e * (4 + 4 * 2 ^ (n + 1)))) := by
  obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := hx
  refine ⟨_, _, _, leading_one (enclose (enclose hA he) (by decide : 0 < 2)),
    leading_one hB, leading_one hC, ?_⟩
  norm_num [frame, extra, pow_add] <;> ring

set_option maxHeartbeats 1200000 in
private theorem large_odd (n x : ℕ) (hn : 3 ≤ n) (ho : x % 2 = 1)
    (hl : 16 * 2 ^ (n + 1) ≤ x) (hu : x < 32 * 2 ^ (n + 1)) : Triple x := by
  let H := 2 ^ (n + 1)
  have hH : 4 ≤ H := scale_bound hn
  have useTwo (e : ℕ) (he : e < 2) :
      let d := 14 * H + 3 + e * (2 + 4 * H)
      2 * H + d ≤ x + 8 → x + 4 ≤ 8 * H + d → x % 2 = d % 2 → Triple x := by
    intro d hlo hup hpar
    obtain ⟨y, hy₁, hy₂, hy⟩ := offset hH hlo hup hpar
    rw [← hy]
    exact finish_two (covers_all n 2 hn (Or.inl rfl) y hy₁ hy₂) he
  have useFour (e : ℕ) (he : e < 2) :
      let d := 22 * H + 3 + e * (4 + 4 * H)
      2 * H + d ≤ x + 8 → x + 4 ≤ 8 * H + d → x % 2 = d % 2 → Triple x := by
    intro d hlo hup hpar
    obtain ⟨y, hy₁, hy₂, hy⟩ := offset hH hlo hup hpar
    rw [← hy]
    exact finish_four (covers_all n 4 hn (Or.inr rfl) y hy₁ hy₂) he
  change 16 * H ≤ x at hl
  change x < 32 * H at hu
  by_cases h₁ : x < 22 * H
  · apply useTwo 0 <;> norm_num <;> omega
  by_cases h₂ : x < 26 * H
  · apply useTwo 1 <;> norm_num <;> omega
  by_cases h₃ : x < 30 * H
  · apply useFour 0 <;> norm_num <;> omega
  · apply useFour 1 <;> norm_num <;> omega

/-- Short palindrome codes reserve 0 and 1 for the two shortest words.
The remaining codes store an interior width and a three-bit half-word. -/
private def shortPal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => frame (k / 8) (mirror (k / 8) (k % 8)) 1

private theorem short_genuine : ∀ k : ℕ, isBinaryPalindrome (shortPal k) = true
  | 0 => pal_zero
  | 1 => pal_one
  | k + 2 => leading_one (mirror_padded (k / 8) (k % 8))

/-- Three six-bit codes give a triple of genuine palindromes. -/
private def shortValue (k : ℕ) : ℕ :=
  shortPal (k / 4096) + shortPal (k / 64 % 64) + shortPal (k % 64)

set_option maxHeartbeats 1600000 in
private theorem short_table : ∀ i : ℕ, 0 ≤ i → i < 128 → ∃ k, shortValue k = 2 * i + 1 :=
  table_sound (value := shortValue) (target := fun i => 2 * i + 1) (start := 0) (top := 128)
    (ks :=
      [ 1, 2, 10, 11, 18, 4178, 4242, 19, 26, 4186, 28, 4188,
        4252, 27, 4187, 29, 34, 4194, 4258, 4770, 4834, 5282, 36, 4196,
        4260, 35, 4195, 4259, 4771, 4835, 5283, 37, 42, 4202, 4266, 4778,
        46, 4206, 4270, 4782, 4846, 5294, 44, 4204, 4268, 4780, 48, 4208,
        4272, 43, 4203, 4267, 4779, 47, 4207, 4271, 4783, 4847, 5295, 45,
        4205, 4269, 4781, 49, 50, 4210, 4274, 4786, 4850, 5298, 5933, 5361,
        5362, 5810, 5937, 5938, 54, 4214, 4278, 4790, 4854, 5302, 52, 4212,
        4276, 4788, 4852, 5300, 9396, 6385, 5364, 5812, 6006, 5940, 56, 4216,
        4280, 51, 4211, 4275, 4787, 4851, 5299, 5816, 9912, 5363, 5811, 6962,
        5880, 55, 4215, 4279, 4791, 4855, 5303, 53, 4213, 4277, 4789, 4853,
        5301, 9397, 42165, 5365, 5813, 6007, 5941, 57 ])
    (by decide +kernel)

private theorem odd_triple (x : ℕ) (ho : x % 2 = 1) : Triple x := by
  by_cases hs : x < 256
  · obtain ⟨k, hk⟩ := short_table (x / 2) (Nat.zero_le _) (by omega)
    exact ⟨_, _, _, short_genuine (k / 4096), short_genuine (k / 64 % 64),
      short_genuine (k % 64), hk.trans (by omega)⟩
  have hlog : 8 ≤ Nat.log 2 x :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (show (2 : ℕ) ^ 8 ≤ x from Nat.le_of_not_lt hs)
  let n := Nat.log 2 x - 5
  have hn : 3 ≤ n := by
    dsimp [n]
    omega
  have he : Nat.log 2 x = n + 1 + 4 := by
    dsimp [n]
    omega
  have hscl : (2 : ℕ) ^ Nat.log 2 x = 16 * 2 ^ (n + 1) := by
    rw [he, pow_add]
    ring
  have hl := Nat.pow_log_le_self 2 (show x ≠ 0 by omega)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  rw [hscl] at hl
  change x < 2 ^ (Nat.log 2 x + 1) at hu
  rw [pow_succ, hscl] at hu
  exact large_odd n x hn ho hl (by omega)

/-! ## Positivity of the ordered count -/

private theorem count_pos {n u v w x : ℕ} (hu : isBinaryPalindrome u = true)
    (hv : isBinaryPalindrome v = true) (hw : isBinaryPalindrome w = true)
    (hx : isBinaryPalindrome x = true) (hs : u + v + w + x = n) : 0 < a n := by
  unfold a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨u, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨v, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨w, Finset.mem_range.mpr (by omega), ?_⟩
  have hlast : n - (u + v + w) = x := by omega
  simp [hlast, hu, hv, hw, hx]

/-- Every natural number has an ordered representation by four binary palindromes. -/
theorem positive (n : ℕ) : 0 < a n := by
  by_cases hn : n = 0
  · subst n
    exact count_pos pal_zero pal_zero pal_zero pal_zero rfl
  by_cases ho : n % 2 = 1
  · obtain ⟨u, v, w, hu, hv, hw, hs⟩ := odd_triple n ho
    exact count_pos hu hv hw pal_zero (by omega)
  · obtain ⟨u, v, w, hu, hv, hw, hs⟩ := odd_triple (n - 1) (by omega)
    exact count_pos hu hv hw pal_one (by omega)

theorem conjecture (n : ℕ) : 0 < a n :=
  positive n

end OeisA261680
