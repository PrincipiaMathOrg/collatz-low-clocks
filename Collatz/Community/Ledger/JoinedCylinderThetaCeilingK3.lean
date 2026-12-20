import Mathlib
import Collatz.Community.Ledger.JoinedCylinderThetaCeilingAssembly

/-! JoinedCylinderThetaCeilingK3 (lean-g, 2026-12-18).
Case split completion for lean-0105644e2c0d: for k >= 3 the
numeric core is strict, so even non-strict theta/phase bounds
give theta * C > 32/9. Together with the k = 2 equality
(JoinedCylinderThetaCeilingSharp) this pins exactly when the
strict hypotheses are needed. Explicit hypotheses only;
embedding at actual cylinders NOT established. -/

namespace CollatzConjecture.JoinedCylinderThetaCeilingK3

/-- Strict numeric core, integer form, for k >= 3. -/
theorem numeric_core_strict {k : ℕ} (hk : 3 ≤ k) :
    32 * 3 ^ k < 9 * 2 ^ (2 * 3 ^ (k - 1) - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk1 : 1 ≤ k := by omega
    have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1]
      rw [pow_succ]
      ring
    have hexp : 2 * 3 ^ k - 1
        = (2 * 3 ^ (k - 1) - 1) + 4 * 3 ^ (k - 1) := by
      rw [h3k]
      have hpos : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hfactor : 3 ≤ 2 ^ (4 * 3 ^ (k - 1)) := by
      have hpos : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
      calc (3 : ℕ) ≤ 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (4 * 3 ^ (k - 1)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstep : 9 * 2 ^ (2 * 3 ^ (k - 1) - 1) * 3
        ≤ 9 * 2 ^ (2 * 3 ^ k - 1) := by
      rw [hexp, pow_add]
      have hmul := Nat.mul_le_mul_left
        (9 * 2 ^ (2 * 3 ^ (k - 1) - 1)) hfactor
      calc 9 * 2 ^ (2 * 3 ^ (k - 1) - 1) * 3
          ≤ 9 * 2 ^ (2 * 3 ^ (k - 1) - 1) * 2 ^ (4 * 3 ^ (k - 1)) := hmul
        _ = 9 * (2 ^ (2 * 3 ^ (k - 1) - 1) * 2 ^ (4 * 3 ^ (k - 1))) := by
          ring
    calc 32 * 3 ^ (k + 1) = (32 * 3 ^ k) * 3 := by rw [pow_succ]; ring
      _ < (9 * 2 ^ (2 * 3 ^ (k - 1) - 1)) * 3 :=
        mul_lt_mul_of_pos_right ih (by norm_num)
      _ = 9 * 2 ^ (2 * 3 ^ (k - 1) - 1) * 3 := by ring
      _ ≤ 9 * 2 ^ (2 * 3 ^ k - 1) := hstep
      _ = 9 * 2 ^ (2 * 3 ^ (k + 1 - 1) - 1) := by
        rw [Nat.add_sub_cancel]

/-- Strict numeric core in ℚ for k >= 3. -/
theorem numeric_core_rat_strict {k : ℕ} (hk : 3 ≤ k) :
    (32 : ℚ) / 9 < (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) / (3 : ℚ) ^ k := by
  have h := numeric_core_strict hk
  have h3 : (0 : ℚ) < (3 : ℚ) ^ k := by positivity
  have hcast : (32 : ℚ) * (3 : ℚ) ^ k
      < 9 * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) := by
    exact_mod_cast h
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 9) h3]
  linarith [hcast]

/-- For k >= 3, non-strict theta/phase bounds already give
theta * C > 32/9. -/
theorem theta_mul_C_gt_of_k_ge_three {k f : ℕ} (hk : 3 ≤ k)
    {theta C : ℚ}
    (htheta_ge : 1 / (2 : ℚ) ^ f ≤ theta)
    (hphase : ((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
      / (3 : ℚ) ^ k ≤ C) :
    (32 : ℚ) / 9 < theta * C := by
  have h2f : (0 : ℚ) < (2 : ℚ) ^ f := by positivity
  have htheta_pos : 0 < theta :=
    lt_of_lt_of_le (by positivity : (0 : ℚ) < 1 / (2 : ℚ) ^ f) htheta_ge
  have hphase_pos : (0 : ℚ)
      < ((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1)) / (3 : ℚ) ^ k := by
    positivity
  have hsimp : (1 / (2 : ℚ) ^ f)
        * (((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1)) / (3 : ℚ) ^ k)
      = (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) / (3 : ℚ) ^ k := by
    rw [mul_div_assoc, ← mul_assoc,
      one_div_mul_cancel (ne_of_gt h2f), one_mul]
  calc (32 : ℚ) / 9
      < (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) / (3 : ℚ) ^ k :=
        numeric_core_rat_strict hk
    _ = (1 / (2 : ℚ) ^ f)
          * (((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
            / (3 : ℚ) ^ k) := hsimp.symm
    _ ≤ theta
          * (((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
            / (3 : ℚ) ^ k) :=
        mul_le_mul_of_nonneg_right htheta_ge (le_of_lt hphase_pos)
    _ ≤ theta * C :=
        mul_le_mul_of_nonneg_left hphase (le_of_lt htheta_pos)

end CollatzConjecture.JoinedCylinderThetaCeilingK3
