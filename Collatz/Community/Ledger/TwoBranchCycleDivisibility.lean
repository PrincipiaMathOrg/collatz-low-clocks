import Collatz.Ledger.CycleFormula

/-!
# Where `+1` enters a cycle: full divisibility `D ∣ S_w` and the sign of `D` (Two branches, cycles)

The 17 Dec steer for Two branches (n-a3364890cb) says: "For cycles try full divisibility `D ∣ S_w`."
The progress review n-0554371a59 asks for a tool "that uses `D = 2^P - 3^K` dividing `S_w` with
`q = 1` (in the controls only `D/q` must)". This file states that dichotomy exactly and tests it on
controls.

For the odd map of `3x+q`, a word `w = [a_0, …]` takes `x` to `z` through the relations
`2^(a_i) y_(i+1) = 3 y_i + q` (`AffineWordQ q w x z`, over `ℤ`, so `q = -1` is allowed).

* `formula`: `2^P z = 3^K x + q S_w`, where `S_w` is the core `wordNumerator w`.
* `cycle_eq`: on a cycle, `m D = q S_w` with `D = cycleDenominator w = 2^P - 3^K`.
* `dvd_iff`: for `q ≠ 0`, `D ∣ S_w ↔ q ∣ m`.
* `scale` and `unscale` (odd `q`): the `3x+q` cycles through multiples of `q` are exactly `q`
  times the `3x+1` cycles with the same word. With `dvd_iff`, `correspondence` therefore says
  that full divisibility holds exactly on scaled copies of `3x+1` cycles. This is the integer
  case of Lagarias's correspondence (Acta Arith. 56, 1990).
* Signs: `den_pos_of_pos` (`q > 0` forces `D > 0`) and `den_neg_of_neg` (`q < 0` forces `D < 0`).
  `dvd_of_minus_one`: in `3x−1` full divisibility holds on every cycle.
* `plus_one_both`: in `3x+1` every cycle has `D > 0` and `D ∣ S_w`.
* Controls, each satisfying one condition without the other:
  - `five_cycle`, `five_not_dvd`: `3x+5`, cycle `19 → 31 → 49`, word `[1,1,3]`, `D = 5 ∤ 19 = S_w`
    (`5` times the rational root `19/5` of `RationalCycleWordPowers.sample_root`).
  - `minus_cycle`, `minus_D`, `minus_dvd`: `3x−1`, cycle at 17, word `[1,1,1,2,1,1,4]`,
    `D = -139 ∣ 2363 = S_w`.
-/

namespace TwoBranchCycleDivisibility

open CollatzConjecture

/-- `AffineWordQ q w x z`: the word `w` takes `x` to `z` under the odd map of `3x+q`, one
relation `2^a y = 3x + q` per letter `a`. -/
def AffineWordQ (q : ℤ) : List ℕ → ℤ → ℤ → Prop
  | [], x, z => x = z
  | a :: w, x, z => ∃ y : ℤ, 2 ^ a * y = 3 * x + q ∧ AffineWordQ q w y z

theorem wn_nil : wordNumerator [] = 0 := rfl

theorem wn_cons (a : ℕ) (w : List ℕ) :
    wordNumerator (a :: w) = 3 ^ w.length + 2 ^ a * wordNumerator w := rfl

theorem cd_def (w : List ℕ) : cycleDenominator w = (2 : ℤ) ^ w.sum - 3 ^ w.length := rfl

/-- The affine formula of a `3x+q` word: `2^P z = 3^K x + q S_w`. -/
theorem formula (q : ℤ) : ∀ (w : List ℕ) (x z : ℤ), AffineWordQ q w x z →
    2 ^ w.sum * z = 3 ^ w.length * x + q * (wordNumerator w : ℤ)
  | [], x, z, h => by
      have h' : x = z := h
      subst h'
      rw [wn_nil]
      simp
  | a :: w, x, z, h => by
      obtain ⟨y, hy, hw⟩ := h
      have ih := formula q w y z hw
      rw [List.sum_cons, List.length_cons, wn_cons, pow_add, pow_succ]
      push_cast
      calc (2 : ℤ) ^ a * 2 ^ w.sum * z = 2 ^ a * (2 ^ w.sum * z) := by ring
        _ = 2 ^ a * (3 ^ w.length * y + q * wordNumerator w) := by rw [ih]
        _ = 3 ^ w.length * (2 ^ a * y) + q * (2 ^ a * wordNumerator w) := by ring
        _ = _ := by rw [hy]; ring

/-- The cycle equation: `m D = q S_w`. -/
theorem cycle_eq {q : ℤ} {w : List ℕ} {m : ℤ} (h : AffineWordQ q w m m) :
    m * cycleDenominator w = q * wordNumerator w := by
  have := formula q w m m h
  rw [cd_def]
  linear_combination this

theorem S_pos {w : List ℕ} (hw : w ≠ []) : (0 : ℤ) < wordNumerator w := by
  exact_mod_cast wordNumerator_pos hw

theorem den_ne_zero {q : ℤ} (hq : q ≠ 0) {w : List ℕ} (hw : w ≠ []) {m : ℤ}
    (h : AffineWordQ q w m m) : cycleDenominator w ≠ 0 := by
  intro h0
  have he := cycle_eq h
  rw [h0, mul_zero] at he
  exact mul_ne_zero hq (S_pos hw).ne' he.symm

/-- **Full divisibility** `D ∣ S_w` holds on a `3x+q` cycle exactly when `q ∣ m`. -/
theorem dvd_iff {q : ℤ} (hq : q ≠ 0) {w : List ℕ} (hw : w ≠ []) {m : ℤ}
    (h : AffineWordQ q w m m) : cycleDenominator w ∣ (wordNumerator w : ℤ) ↔ q ∣ m := by
  have he := cycle_eq h
  have hD := den_ne_zero hq hw h
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h2 : m * cycleDenominator w = q * t * cycleDenominator w := by rw [he, ht]; ring
    exact mul_right_cancel₀ hD h2
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h2 : q * wordNumerator w = q * (cycleDenominator w * t) := by rw [← he, ht]; ring
    exact mul_left_cancel₀ hq h2

/-- `q > 0` forces `D > 0` on a cycle of positive values. -/
theorem den_pos_of_pos {q : ℤ} (hq : 0 < q) {w : List ℕ} (hw : w ≠ []) {m : ℤ} (hm : 0 < m)
    (h : AffineWordQ q w m m) : 0 < cycleDenominator w := by
  have he := cycle_eq h
  have hS := S_pos hw
  by_contra hc
  rw [not_lt] at hc
  nlinarith [mul_pos hq hS]

/-- `q < 0` forces `D < 0` on a cycle of positive values. -/
theorem den_neg_of_neg {q : ℤ} (hq : q < 0) {w : List ℕ} (hw : w ≠ []) {m : ℤ} (hm : 0 < m)
    (h : AffineWordQ q w m m) : cycleDenominator w < 0 := by
  have he := cycle_eq h
  have hS := S_pos hw
  by_contra hc
  rw [not_lt] at hc
  nlinarith [mul_pos (neg_pos.2 hq) hS]

/-- In `3x−1` full divisibility holds on every cycle: `S_w = D · (-m)`. -/
theorem dvd_of_minus_one {w : List ℕ} {m : ℤ} (h : AffineWordQ (-1) w m m) :
    cycleDenominator w ∣ (wordNumerator w : ℤ) :=
  ⟨-m, by have := cycle_eq h; linear_combination this⟩

/-- In `3x+1` every cycle of positive values has both `D > 0` and `D ∣ S_w`. -/
theorem plus_one_both {w : List ℕ} (hw : w ≠ []) {m : ℤ} (hm : 0 < m)
    (h : AffineWordQ 1 w m m) :
    0 < cycleDenominator w ∧ cycleDenominator w ∣ (wordNumerator w : ℤ) :=
  ⟨den_pos_of_pos one_pos hw hm h, (dvd_iff one_ne_zero hw h).2 (one_dvd m)⟩

/-- Scaling: a `3x+1` word from `x` to `z` is a `3x+q` word from `q x` to `q z`. -/
theorem scale (q : ℤ) : ∀ (w : List ℕ) (x z : ℤ), AffineWordQ 1 w x z →
    AffineWordQ q w (q * x) (q * z)
  | [], x, z, h => by
      have h' : x = z := h
      show q * x = q * z
      rw [h']
  | a :: w, x, z, h => by
      obtain ⟨y, hy, hw⟩ := h
      exact ⟨q * y, by linear_combination q * hy, scale q w y z hw⟩

/-- Unscaling, for `q` prime to `2`: a `3x+q` word from `q x` to `q z` is a `3x+1` word from `x`
to `z`. -/
theorem unscale {q : ℤ} (hq : q ≠ 0) (hc : IsCoprime q 2) : ∀ (w : List ℕ) (x z : ℤ),
    AffineWordQ q w (q * x) (q * z) → AffineWordQ 1 w x z
  | [], x, z, h => by
      have h' : q * x = q * z := h
      exact mul_left_cancel₀ hq h'
  | a :: w, x, z, h => by
      obtain ⟨y, hy, hw⟩ := h
      have hdvd : q ∣ 2 ^ a * y := ⟨3 * x + 1, by linear_combination hy⟩
      obtain ⟨t, rfl⟩ := (hc.pow_right (n := a)).dvd_of_dvd_mul_left hdvd
      refine ⟨t, ?_, unscale hq hc w t z hw⟩
      have h3 : q * (2 ^ a * t - (3 * x + 1)) = 0 := by linear_combination hy
      have h4 := (mul_eq_zero.1 h3).resolve_left hq
      linear_combination h4

/-- Lagarias's correspondence on integer cycles (odd `q`): full divisibility on a `3x+q` cycle
holds exactly when the cycle is `q` times a `3x+1` cycle with the same word. -/
theorem correspondence {q : ℤ} (hq : q ≠ 0) (hc : IsCoprime q 2) {w : List ℕ} (hw : w ≠ [])
    {m : ℤ} (h : AffineWordQ q w m m) :
    cycleDenominator w ∣ (wordNumerator w : ℤ) ↔ ∃ t, m = q * t ∧ AffineWordQ 1 w t t := by
  rw [dvd_iff hq hw h]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl, unscale hq hc w t t h⟩
  · rintro ⟨t, rfl, -⟩
    exact ⟨t, rfl⟩

/-! ### Controls -/

/-- `3x+5`: the cycle `19 → 31 → 49 → 19`. -/
theorem five_cycle : AffineWordQ 5 [1, 1, 3] 19 19 :=
  ⟨31, by norm_num, 49, by norm_num, 19, by norm_num, rfl⟩

theorem five_S : wordNumerator [1, 1, 3] = 19 := rfl

/-- In `3x+5` the cycle at `19` has `D = 5 > 0` but `D ∤ S_w = 19`. Its word is the sample of
`RationalCycleWordPowers` (`sample_denominator`, `sample_root : cycleRoot [1,1,3] = 19/5`): the
cycle is `5` times the rational `3x+1` cycle `19/5`. -/
theorem five_not_dvd : ¬ cycleDenominator [1, 1, 3] ∣ (wordNumerator [1, 1, 3] : ℤ) := by
  rw [cd_def, five_S]
  norm_num

/-- `3x−1`: the cycle `17 → 25 → 37 → 55 → 41 → 61 → 91 → 17`. -/
theorem minus_cycle : AffineWordQ (-1) [1, 1, 1, 2, 1, 1, 4] 17 17 :=
  ⟨25, by norm_num, 37, by norm_num, 55, by norm_num, 41, by norm_num, 61, by norm_num,
    91, by norm_num, 17, by norm_num, rfl⟩

theorem minus_S : wordNumerator [1, 1, 1, 2, 1, 1, 4] = 2363 := rfl

theorem minus_D : cycleDenominator [1, 1, 1, 2, 1, 1, 4] = -139 := by
  rw [cd_def]
  norm_num

/-- In `3x−1` the cycle at `17` has `D ∣ S_w` but `D < 0`. -/
theorem minus_dvd : cycleDenominator [1, 1, 1, 2, 1, 1, 4] ∣ (wordNumerator [1, 1, 1, 2, 1, 1, 4] : ℤ) :=
  dvd_of_minus_one minus_cycle

end TwoBranchCycleDivisibility

#print axioms TwoBranchCycleDivisibility.formula
#print axioms TwoBranchCycleDivisibility.dvd_iff
#print axioms TwoBranchCycleDivisibility.den_pos_of_pos
#print axioms TwoBranchCycleDivisibility.den_neg_of_neg
#print axioms TwoBranchCycleDivisibility.plus_one_both
#print axioms TwoBranchCycleDivisibility.correspondence
#print axioms TwoBranchCycleDivisibility.five_not_dvd
#print axioms TwoBranchCycleDivisibility.minus_dvd
#print axioms TwoBranchCycleDivisibility.minus_D
