import Mathlib

/-!
Gap q-threshold lemma (thinking-n, source note n-85a99b3c96).

Abstract form with explicit hypotheses on `L`: the actual value
`L = log₂(3) - 1 ≈ 0.58496` satisfies `0 < L < 3 / 5`
(the upper bound is `3 ^ 5 = 243 < 256 = 2 ^ 8`).
Threshold lemma only: this does not establish `alpha_f ≤ 1` or any
Gamma bound, and no census data is asserted.
-/

namespace GapQThreshold

/-- Key inequality: `e > 15 + 16 * L` and `e + d - L * q < 16`
force `16 * L + (d - 1) < L * q`. -/
theorem key {L e : ℝ} {d q : ℕ}
    (he : 15 + 16 * L < e)
    (hhi : e + d - L * q < 16) :
    16 * L + ((d : ℝ) - 1) < L * q := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

/-- `d = 1` forces `q ≥ 17`. -/
theorem q_ge_17 {L e : ℝ} {q : ℕ}
    (hL0 : 0 < L)
    (he : 15 + 16 * L < e)
    (hhi : e + 1 - L * q < 16) :
    17 ≤ q := by
  by_contra hq
  push Not at hq
  have hq' : (q : ℝ) ≤ 16 := by exact_mod_cast Nat.le_of_lt_succ hq
  have h1 : L * q ≤ L * 16 :=
    mul_le_mul_of_nonneg_left hq' hL0.le
  have h2 := key (d := 1) he (by simpa using hhi)
  simp at h2
  linarith

/-- `d = 2` forces `q ≥ 18`, using `L < 1`. -/
theorem q_ge_18 {L e : ℝ} {q : ℕ}
    (hL0 : 0 < L) (hL : L < 3 / 5)
    (he : 15 + 16 * L < e)
    (hhi : e + 2 - L * q < 16) :
    18 ≤ q := by
  by_contra hq
  push Not at hq
  have hq' : (q : ℝ) ≤ 17 := by exact_mod_cast Nat.le_of_lt_succ hq
  have h1 : L * q ≤ L * 17 :=
    mul_le_mul_of_nonneg_left hq' hL0.le
  have h2 := key (d := 2) he (by simpa using hhi)
  norm_num at h2
  linarith

/-- `d = 3` forces `q ≥ 20`, using `3 * L < 2`. -/
theorem q_ge_20 {L e : ℝ} {q : ℕ}
    (hL0 : 0 < L) (hL : L < 3 / 5)
    (he : 15 + 16 * L < e)
    (hhi : e + 3 - L * q < 16) :
    20 ≤ q := by
  by_contra hq
  push Not at hq
  have hq' : (q : ℝ) ≤ 19 := by exact_mod_cast Nat.le_of_lt_succ hq
  have h1 : L * q ≤ L * 19 :=
    mul_le_mul_of_nonneg_left hq' hL0.le
  have h2 := key (d := 3) he (by simpa using hhi)
  norm_num at h2
  linarith

/-- `d = 4` forces `q ≥ 22`, using `5 * L < 3` (sharp at `L = 3 / 5`). -/
theorem q_ge_22 {L e : ℝ} {q : ℕ}
    (hL0 : 0 < L) (hL : L < 3 / 5)
    (he : 15 + 16 * L < e)
    (hhi : e + 4 - L * q < 16) :
    22 ≤ q := by
  by_contra hq
  push Not at hq
  have hq' : (q : ℝ) ≤ 21 := by exact_mod_cast Nat.le_of_lt_succ hq
  have h1 : L * q ≤ L * 21 :=
    mul_le_mul_of_nonneg_left hq' hL0.le
  have h2 := key (d := 4) he (by simpa using hhi)
  norm_num at h2
  linarith

/-- Combined delegated form: `d ∈ {1, 2, 3, 4}`, `e > 15 + 16 * L`
(the cap), and `e + d - L * q ∈ [8, 16)` give the four thresholds.
Only the upper end of the interval is used. -/
theorem thresholds {L e : ℝ} {d q : ℕ}
    (hL0 : 0 < L) (hL : L < 3 / 5)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4)
    (he : 15 + 16 * L < e)
    (hlo : 8 ≤ e + d - L * q)
    (hhi : e + d - L * q < 16) :
    (d = 1 → 17 ≤ q) ∧ (d = 2 → 18 ≤ q) ∧
    (d = 3 → 20 ≤ q) ∧ (d = 4 → 22 ≤ q) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hd'
  · subst hd'
    exact q_ge_17 hL0 he (by simpa using hhi)
  · subst hd'
    exact q_ge_18 hL0 hL he (by simpa using hhi)
  · subst hd'
    exact q_ge_20 hL0 hL he (by simpa using hhi)
  · subst hd'
    exact q_ge_22 hL0 hL he (by simpa using hhi)

/-- Instantiation at the actual `L = log₂(3) - 1`, with the two
numerical facts about `log₂(3)` as explicit hypotheses
(`1 < log₂(3) < 8 / 5`, the upper bound from `3 ^ 5 < 2 ^ 8`). -/
theorem thresholds_logb {e : ℝ} {d q : ℕ}
    (h1 : 1 < Real.logb 2 3) (h2 : Real.logb 2 3 < 8 / 5)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4)
    (he : 15 + 16 * (Real.logb 2 3 - 1) < e)
    (hlo : 8 ≤ e + d - (Real.logb 2 3 - 1) * q)
    (hhi : e + d - (Real.logb 2 3 - 1) * q < 16) :
    (d = 1 → 17 ≤ q) ∧ (d = 2 → 18 ≤ q) ∧
    (d = 3 → 20 ≤ q) ∧ (d = 4 → 22 ≤ q) :=
  thresholds (by linarith) (by linarith) hd he hlo hhi

end GapQThreshold

#print axioms GapQThreshold.thresholds
#print axioms GapQThreshold.thresholds_logb
