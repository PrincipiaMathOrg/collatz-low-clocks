import Mathlib
import Collatz.Community.Ledger.QBCdeaMaxOverS

/-!
[lean-h] Stage 1 of lean-8c44aa9dde76
(Q(B) delta>=2 CDEA elimination sharp c >= 1280/18531,
paper n-e0caf66a60, script
audit/verify_thinking_e_qb_delta_ge2_cdea_sharp.py ALL PASS).
Tail bracket T >= (3/2)^8 and box-bound arithmetic, reusing the
landed QBCdeaMaxOverS diffA/diffD/diffM and weighted identity.
Identification of diffs with beta order values is a caller
hypothesis.  Finite box (delta2 s0-4 / delta3 s0-1, a1-6, t1-7)
and the range case-split are NOT in this stage.
-/

namespace CollatzConjecture.QBCdeaDeltaGe2Stage1

open CollatzConjecture.QBCdeaMaxOverS

/-- a = 0 degenerate case: X = 1 makes D_A vanish. -/
theorem diffA_eq_zero_of_X_eq_one (c A Y U V : ℝ) :
    diffA c A 1 Y U V = 0 := by
  unfold diffA
  ring

/-- Consumer form, X*U*V*Y <= 1 case, A = c+2 (landed weighted
    identity via exists_partner_ge_of_prod_le_one). -/
theorem exists_partner_ge_of_prod_le_one_deltaGe2
    {c X Y U V bCDEA bACDE bDEAC : ℝ}
    (hc : 1280 / 18531 ≤ c) (hX0 : 0 ≤ X) (hX : X < 1) (hY : Y < 1)
    (hprod : X * U * V * Y ≤ 1)
    (hidA : bACDE = bCDEA + diffA c (c + 2) X Y U V)
    (hidD : bDEAC = bCDEA + diffD c (c + 2) X Y U V) :
    bCDEA ≤ max bACDE bDEAC :=
  exists_partner_ge_of_prod_le_one (by linarith) hX0 hX hY hprod hidA hidD

/-- Concrete tail bracket, delta >= 2 regime: c >= 1280/18531,
    T = (3/2)^(d-a) >= (3/2)^8 = 6561/256. -/
theorem tail_bracket_deltaGe2 {c T : ℝ} {a : ℕ} (ha : 1 ≤ a)
    (hc : 1280 / 18531 ≤ c) (hT : 6561 / 256 ≤ T) :
    (c + 2) * (1 - (1 / 3 : ℝ) ^ a)
      ≤ (1 - (1 / 2 : ℝ) ^ a) * 2 * c * T := by
  have hX : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ a := by
    have h : (1 / 2 : ℝ) ^ a ≤ 1 := by
      apply pow_le_one₀ <;> norm_num
    linarith
  have hfac := one_sub_third_pow_le ha
  have h1 : (c + 2) * (1 - (1 / 3 : ℝ) ^ a)
      ≤ (c + 2) * (4 / 3 * (1 - (1 / 2 : ℝ) ^ a)) :=
    mul_le_mul_of_nonneg_left hfac (by linarith)
  have hkey : 4 ≤ c * (3 * T - 2) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ c - 1280 / 18531 by linarith)
      (show (0:ℝ) ≤ T - 6561 / 256 by linarith)]
  have h2 : (c + 2) * (4 / 3) ≤ 2 * c * T := by linarith
  have h3 : (c + 2) * (4 / 3 * (1 - (1 / 2 : ℝ) ^ a))
      ≤ (1 - (1 / 2 : ℝ) ^ a) * 2 * c * T := by
    calc (c + 2) * (4 / 3 * (1 - (1 / 2 : ℝ) ^ a))
        = ((c + 2) * (4 / 3)) * (1 - (1 / 2 : ℝ) ^ a) := by ring
      _ ≤ (2 * c * T) * (1 - (1 / 2 : ℝ) ^ a) :=
          mul_le_mul_of_nonneg_right h2 hX
      _ = (1 - (1 / 2 : ℝ) ^ a) * 2 * c * T := by ring
  linarith

/-- Tail D_M nonneg, delta >= 2 regime (abstract; identification
    caller hypothesis, a <= d so the m = r partner is in range). -/
theorem diffM_nonneg_tail_deltaGe2 {c V T : ℝ} {a : ℕ} (ha : 1 ≤ a)
    (hc : 1280 / 18531 ≤ c) (hT : 6561 / 256 ≤ T) (hV : 0 ≤ V) :
    0 ≤ diffM c (c + 2) ((1 / 2 : ℝ) ^ a) V ((3 / 2 : ℝ) ^ a * T) a :=
  diffM_nonneg_of_bracket c (c + 2) V T a hV
    (tail_bracket_deltaGe2 ha hc hT)

/-- Box-bound arithmetic: XU <= (3/4)*(3/2)^7 = 6561/512 in the
    remaining case d-a <= 7, a >= 1. -/
theorem box_xu_bound : (3 / 4 : ℝ) * (3 / 2) ^ 7 = 6561 / 512 := by
  norm_num

/-- delta >= 4 impossible in the box: 2^-4 < 512/6561. -/
theorem box_delta_le_three : (1 / 16 : ℝ) < 512 / 6561 := by
  norm_num

/-- delta = 2 box range: s <= 4, since (3/4)^5 < 4*(512/6561). -/
theorem box_delta2_s_le_four : (3 / 4 : ℝ) ^ 5 < 4 * (512 / 6561) := by
  norm_num

/-- delta = 3 box range: s <= 1, since (3/4)^2 < 8*(512/6561). -/
theorem box_delta3_s_le_one : (3 / 4 : ℝ) ^ 2 < 8 * (512 / 6561) := by
  norm_num

/-- Box a-range: a <= 6, since (3/4)^7*(3/2)^7 < 4. -/
theorem box_a_le_six : (3 / 4 : ℝ) ^ 7 * (3 / 2) ^ 7 < 4 := by
  norm_num

/-- Sharpness window below the threshold is nonempty. -/
theorem sharpness_window : (1152 : ℝ) / 18595 < 1280 / 18531 := by
  norm_num

end CollatzConjecture.QBCdeaDeltaGe2Stage1
