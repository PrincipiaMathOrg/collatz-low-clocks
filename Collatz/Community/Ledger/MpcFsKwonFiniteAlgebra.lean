import Mathlib

/-!
# MPC / FS / Kwon / extremal / phase-avg / beta-r / hazard finite algebra

Abstract finite algebra for `lean-44d84a5d0f8b` (thinking-f), auditing
notes n-f6b36f9b66, n-8a25e32a8b, n-9c857c79ed, n-b79333da31, n-5de34219a1.
Exact rational identities and counterexamples only. Persistence is NOT
established; no Collatz instantiation is asserted.
-/

namespace MpcFsKwonFiniteAlgebra

/-- (1) MPC chance-correction identity for rational `k ≥ 2` and any
rational `PC`: `1 - (k/(k-1)) * (1 - PC) = (PC - 1/k) / (1 - 1/k)`. -/
theorem mpc_identity {k : ℚ} (hk : 2 ≤ k) (PC : ℚ) :
    1 - (k / (k - 1)) * (1 - PC) = (PC - 1 / k) / (1 - 1 / k) := by
  have hk0 : k ≠ 0 := by positivity
  have hk1 : k - 1 ≠ 0 := by
    intro h
    have : k = 1 := by linarith [sub_eq_zero.mp h]
    linarith
  field_simp
  ring

theorem mpc_k2_half : 1 - ((2 : ℚ) / (2 - 1)) * (1 - 1 / 2) = 0 := by norm_num

theorem mpc_k2_three_fifths :
    1 - ((2 : ℚ) / (2 - 1)) * (1 - 3 / 5) = 1 / 5 := by norm_num

theorem mpc_k4_eighth :
    1 - ((4 : ℚ) / (4 - 1)) * (1 - 1 / 8) = -1 / 6 := by norm_num

/-- MPC can go negative below chance level: the `k = 4, PC = 1/8` example. -/
theorem mpc_below_chance_negative :
    1 - ((4 : ℚ) / (4 - 1)) * (1 - 1 / 8) < 0 := by norm_num

/-- (2) FS signed differences. -/
theorem fs_examples :
    (50 : ℚ) - 40 = 10 ∧ (50 : ℚ) - 50 = 0 ∧
    (50 : ℚ) - 60 = -10 ∧ (100 : ℚ) - 120 = -20 := by
  norm_num

/-- Kwon ordering reversal: `1/5 + 1/2 > 3/10 + 1/10` although `1/5 < 3/10`,
so the first summand alone does not order the sums. -/
theorem kwon_reversal :
    (1 : ℚ) / 5 + 1 / 2 = 7 / 10 ∧ (3 : ℚ) / 10 + 1 / 10 = 2 / 5 ∧
    (2 : ℚ) / 5 < 7 / 10 ∧ (1 : ℚ) / 5 < 3 / 10 := by
  norm_num

/-- (3) Extremal ratios: same numerator, larger denominator, smaller ratio;
and `1/4 < 1/2`. -/
theorem extremal_examples :
    (2 : ℚ) / 4 = 1 / 2 ∧ (2 : ℚ) / 20 = 1 / 10 ∧
    (1 : ℚ) / 10 < 1 / 2 ∧ (1 : ℚ) / 4 < 1 / 2 := by
  norm_num

/-- (4) Phase averaging: unweighted mean of `1/10, 9/10` is `1/2`, but
count-weighted means are `9/50` (90/10 split) and `41/50` (10/90 split).
Weighting convention changes the value. -/
theorem phase_avg_unweighted : ((1 : ℚ) / 10 + 9 / 10) / 2 = 1 / 2 := by norm_num

theorem phase_avg_weighted_90_10 :
    (90 * (1 / 10 : ℚ) + 10 * (9 / 10)) / 100 = 9 / 50 := by norm_num

theorem phase_avg_weighted_10_90 :
    (10 * (1 / 10 : ℚ) + 90 * (9 / 10)) / 100 = 41 / 50 := by norm_num

theorem phase_avg_weighting_matters :
    (9 : ℚ) / 50 < 1 / 2 ∧ (1 : ℚ) / 2 < 41 / 50 := by norm_num

theorem phase_avg_other :
    ((1 : ℚ) / 2 + 1 / 4) / 2 = 3 / 8 ∧ (2 : ℚ) / 6 = 1 / 3 ∧
    (1 : ℚ) / 3 < 3 / 8 := by
  norm_num

/-- (5) `beta * r` ordering reversal: `3/5 > 2/5` yet
`(3/5)(1/10) = 3/50 < 1/5 = (2/5)(1/2)`; beta alone does not order
the product. -/
theorem beta_r_reversal :
    (3 : ℚ) / 5 * (1 / 10) = 3 / 50 ∧ (2 : ℚ) / 5 * (1 / 2) = 1 / 5 ∧
    (3 : ℚ) / 50 < 1 / 5 ∧ (2 : ℚ) / 5 < 3 / 5 := by
  norm_num

theorem beta_r_equal_products :
    (1 : ℚ) / 2 * (2 / 5) = 1 / 5 ∧ (1 : ℚ) / 5 * 1 = 1 / 5 := by
  norm_num

/-- (6) Hazard: survival products and complements; hazards do not sum
to the failure probability (`1/10 + 1/5 + 1/2 = 4/5 ≠ 16/25`). -/
theorem hazard_survival_cube : (1 - (1 : ℚ) / 2) ^ 3 = 1 / 8 := by norm_num

theorem hazard_survival_product :
    (9 : ℚ) / 10 * (4 / 5) * (1 / 2) = 9 / 25 := by norm_num

theorem hazard_failure_complement : 1 - (9 : ℚ) / 25 = 16 / 25 := by norm_num

theorem hazard_sum_not_failure :
    (1 : ℚ) / 10 + 1 / 5 + 1 / 2 = 4 / 5 ∧ (16 : ℚ) / 25 < 4 / 5 := by
  norm_num

end MpcFsKwonFiniteAlgebra
