import Mathlib.Tactic

namespace CollatzConjecture.S15LowerLyapunov

/-- Exact rounded s=15 min-lift weight from the part statement. -/
def L15 : ℚ := 1346050159 / 899538082

/-- Exact form of the stated maximum bound `11.574`. -/
def M15 : ℚ := 5787 / 500

theorem L15_pos : 0 < L15 := by norm_num [L15]

theorem one_lt_L15 : 1 < L15 := by norm_num [L15]

theorem L15_gt_149 : (149 : ℚ) / 100 < L15 := by norm_num [L15]

theorem L15_lt_three_halves : L15 < 3 / 2 := by norm_num [L15]

/-- The defect from `3/2` is below `1/250` (exact rational check). -/
theorem three_halves_sub_L15_lt : 3 / 2 - L15 < 1 / 250 := by norm_num [L15]

theorem M15_eq : M15 = 11574 / 1000 := by norm_num [M15]

theorem M15_pos : 0 < M15 := by norm_num [M15]

/-- Conditional lower-Lyapunov induction.  Pointwise lift hypotheses only:
    no averaged hypothesis is used.  `P 1 ≥ 1 / M15` is the base supplied by
    a maximum bound `max ≤ M15` in reciprocal form, and each step lifts by
    at least `L15`.  The generated s=15 table/operator identification that
    would supply these hypotheses is not part of this file. -/
theorem lower_bound_of_lift (P : ℕ → ℚ)
    (hbase : 1 / M15 ≤ P 1)
    (hlift : ∀ j : ℕ, 1 ≤ j → L15 * P j ≤ P (j + 1)) :
    ∀ j : ℕ, 1 ≤ j → L15 ^ (j - 1) / M15 ≤ P j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
      simpa using hbase
  | succ j hj ih =>
      have hL : (0 : ℚ) ≤ L15 := le_of_lt L15_pos
      have hstep : L15 * (L15 ^ (j - 1) / M15) ≤ P (j + 1) :=
        le_trans (by exact mul_le_mul_of_nonneg_left ih hL) (hlift j hj)
      have hpow : L15 * (L15 ^ (j - 1) / M15) = L15 ^ (j + 1 - 1) / M15 := by
        have hexp : j + 1 - 1 = (j - 1) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rwa [hpow] at hstep

/-- Same conclusion in the `11.574` decimal form stated in the part. -/
theorem lower_bound_decimal (P : ℕ → ℚ)
    (hbase : 1 / (11574 / 1000 : ℚ) ≤ P 1)
    (hlift : ∀ j : ℕ, 1 ≤ j → L15 * P j ≤ P (j + 1)) :
    ∀ j : ℕ, 1 ≤ j → L15 ^ (j - 1) / (11574 / 1000 : ℚ) ≤ P j := by
  intro j hj
  have h := lower_bound_of_lift P (by rwa [M15_eq] ) hlift j hj
  rwa [M15_eq] at h

end CollatzConjecture.S15LowerLyapunov
