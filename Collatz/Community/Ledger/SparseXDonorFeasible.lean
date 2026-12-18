import Mathlib.Tactic

/-
Sparse X-attached donor nonexistence, step 1: the feasible `(E, m)` table.

Context (notes n-b42190fa15, n-49aed63840; corrected head `[1]` for
tau X, `[0,2,3]` for tau B): a comparable (`alpha < 1`) on-profile
X-attached donor segment of depth `m ≤ 11` has slope
`alpha_X = 2^(E+m-1) / 3^m` (tau X) or `alpha_B = 2^(E+m+1) / 3^m`
(tau B), where `E` is the even count.  This file proves, in cleared
integer form, that `alpha < 1` and `m ≤ 11` force `E ≤ 7` (X) /
`E ≤ 5` (B) and the exact feasible `(E, m)` ranges.  This is step 1 of
the arithmetic core; the Phi valuation bound and the finite triple
check are separate steps, delegated from part lean-5d104e36be81.
-/

namespace SparseXDonorFeasible

/-- Key numeric obstruction: at `E = 8` (X) the slope already exceeds
`1` for every `m ≤ 11`, since `2^(7+m) ≥ 3^m` there (worst case
`m = 11`: `2^18 = 262144 > 177147 = 3^11`). -/
theorem two_pow_seven_add_ge {m : ℕ} (hm : m ≤ 11) :
    3 ^ m ≤ 2 ^ (7 + m) := by
  interval_cases m <;> norm_num

/-- Tau X: `alpha_X < 1` in cleared form `2^(E+m-1) < 3^m`, with
`1 ≤ E` (forced head `[1]`) and `m ≤ 11`, forces `E ≤ 7`. -/
theorem feasible_X_E_le {E m : ℕ} (hE : 1 ≤ E) (hm : m ≤ 11)
    (hα : 2 ^ (E + m - 1) < 3 ^ m) : E ≤ 7 := by
  by_contra h
  push_neg at h
  have h1 : 2 ^ (7 + m) ≤ 2 ^ (E + m - 1) := by
    apply Nat.pow_le_pow_right (by norm_num)
    omega
  have h2 := two_pow_seven_add_ge hm
  omega

/-- Tau B: `alpha_B < 1` in cleared form `2^(E+m+1) < 3^m`, with
`m ≤ 11`, forces `E ≤ 5`. -/
theorem feasible_B_E_le {E m : ℕ} (hm : m ≤ 11)
    (hα : 2 ^ (E + m + 1) < 3 ^ m) : E ≤ 5 := by
  by_contra h
  push_neg at h
  have h1 : 2 ^ (7 + m) ≤ 2 ^ (E + m + 1) := by
    apply Nat.pow_le_pow_right (by norm_num)
    omega
  have h2 := two_pow_seven_add_ge hm
  omega

/-- Tau X feasible table: `E=1:m≥1, E=2:m≥2, E=3:m≥4, E=4:m≥6,
E=5:m≥7, E=6:m≥9, E=7:m=11` (with `m ≤ 11` throughout). -/
theorem feasible_X_table {E m : ℕ} (hE : 1 ≤ E) (hm : m ≤ 11)
    (hα : 2 ^ (E + m - 1) < 3 ^ m) :
    (E = 1 ∧ 1 ≤ m) ∨ (E = 2 ∧ 2 ≤ m) ∨ (E = 3 ∧ 4 ≤ m) ∨
    (E = 4 ∧ 6 ≤ m) ∨ (E = 5 ∧ 7 ≤ m) ∨ (E = 6 ∧ 9 ≤ m) ∨
    (E = 7 ∧ m = 11) := by
  have hE7 := feasible_X_E_le hE hm hα
  interval_cases E <;> interval_cases m <;> (try norm_num at hα) <;> omega

/-- Tau B feasible table: `E=3:m≥7, E=4:m≥9, E=5:m=11`
(with `3 ≤ E` from the forced head `[0,2,3]`, `m ≤ 11`). -/
theorem feasible_B_table {E m : ℕ} (hE : 3 ≤ E) (hm : m ≤ 11)
    (hα : 2 ^ (E + m + 1) < 3 ^ m) :
    (E = 3 ∧ 7 ≤ m) ∨ (E = 4 ∧ 9 ≤ m) ∨ (E = 5 ∧ m = 11) := by
  have hE5 := feasible_B_E_le hm hα
  interval_cases E <;> interval_cases m <;> (try norm_num at hα) <;> omega

/-- Rational slope, tau X, and its cleared form. -/
theorem alphaX_lt_one_iff {E m : ℕ} (hE : 1 ≤ E) :
    (2 : ℚ) ^ (E + m - 1) / 3 ^ m < 1 ↔ 2 ^ (E + m - 1) < 3 ^ m := by
  rw [div_lt_one (by positivity)]
  exact_mod_cast Iff.rfl

/-- Rational slope, tau B, and its cleared form. -/
theorem alphaB_lt_one_iff {E m : ℕ} :
    (2 : ℚ) ^ (E + m + 1) / 3 ^ m < 1 ↔ 2 ^ (E + m + 1) < 3 ^ m := by
  rw [div_lt_one (by positivity)]
  exact_mod_cast Iff.rfl

end SparseXDonorFeasible
