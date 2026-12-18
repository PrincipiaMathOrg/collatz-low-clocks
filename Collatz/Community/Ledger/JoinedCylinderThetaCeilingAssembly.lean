import Mathlib
import Collatz.Community.Ledger.JoinedCylinderThetaCeiling
import Collatz.Community.Ledger.JoinedCylinderThetaCeilingStrict

/-! JoinedCylinderThetaCeilingAssembly (lean-g, 2026-12-18).
Assembly packaging for lean-0105644e2c0d: discharges the explicit
numeric-core hypothesis of JoinedCylinderThetaCeilingStrict using
the landed JoinedCylinderThetaCeiling.numeric_core_rat, and adds
the strict-phase variant. Explicit theta/phase hypotheses only;
embedding of an actual joined cylinder, the phase floor and the
theta bound at actual parameters are NOT established here. -/

namespace CollatzConjecture.JoinedCylinderThetaCeilingAssembly

open CollatzConjecture.JoinedCylinderThetaCeiling
open CollatzConjecture.JoinedCylinderThetaCeilingStrict

/-- Strict theta gives theta * C > 32/9 with no numeric-core
hypothesis: the core is the landed numeric_core_rat. -/
theorem theta_mul_C_gt_of_strict_theta {k f : ℕ} (hk : 2 ≤ k)
    {theta C : ℚ}
    (htheta_gt : 1 / (2 : ℚ) ^ f < theta)
    (hphase : ((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
      / (3 : ℚ) ^ k ≤ C) :
    (32 : ℚ) / 9 < theta * C :=
  theta_mul_C_gt hk (numeric_core_rat hk) htheta_gt hphase

/-- Strict phase gives theta * C > 32/9 under the non-strict
theta bound. -/
theorem theta_mul_C_gt_of_strict_phase {k f : ℕ} (hk : 2 ≤ k)
    {theta C : ℚ}
    (htheta_ge : 1 / (2 : ℚ) ^ f ≤ theta)
    (hphase_gt : ((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
      / (3 : ℚ) ^ k < C) :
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
      ≤ (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) / (3 : ℚ) ^ k :=
        numeric_core_rat hk
    _ = (1 / (2 : ℚ) ^ f)
          * (((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
            / (3 : ℚ) ^ k) := hsimp.symm
    _ ≤ theta
          * (((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
            / (3 : ℚ) ^ k) :=
        mul_le_mul_of_nonneg_right htheta_ge (le_of_lt hphase_pos)
    _ < theta * C := mul_lt_mul_of_pos_left hphase_gt htheta_pos

/-- Non-strict assembly form, re-exported with the numeric core
already discharged in the landed theta_mul_C_ge. -/
theorem theta_mul_C_ge_assembly {k f : ℕ} (hk : 2 ≤ k)
    {theta C : ℚ}
    (htheta : 0 ≤ theta) (hC : 0 ≤ C)
    (htheta_ge : 1 / (2 : ℚ) ^ f ≤ theta)
    (hphase : ((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
      / (3 : ℚ) ^ k ≤ C) :
    (32 : ℚ) / 9 ≤ theta * C :=
  theta_mul_C_ge hk htheta hC htheta_ge hphase

end CollatzConjecture.JoinedCylinderThetaCeilingAssembly
