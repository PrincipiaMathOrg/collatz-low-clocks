import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage6

/-! Fc012CorrectedStage7 for lean-b5a0e173fb47: witness lower bound,
binding case. At delta = 2, t = 2s, c0 = 1/V^2, V = (3/2)^s, the
ACDE gap at i = s+2 is exactly 5/8 - 3/V + 2/V^2 (alpha = 2 - 3U/2
with U = (9/4)V^2, beta = 4 - 3/V), hence >= 5/8 - 4/V. This is one
of three order cases for le_Epeak_of_forall_gap; DEAC/EACD and ACDE
i <= s+1 remain. E sandwich/Gamma NOT established. -/
namespace Fc012CorrectedStage7

open Fc012CorrectedStage1 Fc012CorrectedStage4

theorem gap_r_acde_at_c0 (s delta : ℕ) :
    gap s delta (2 * s) (s + 2) 0 (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
      = 5 / 8 - 3 / (3 / 2 : ℝ) ^ s
        + 2 / ((3 / 2 : ℝ) ^ s) ^ 2 := by
  have hU : (3 / 2 : ℝ) ^ (2 * s + 2)
      = 9 / 4 * ((3 / 2 : ℝ) ^ s) ^ 2 := by
    rw [pow_add, show 2 * s = s * 2 from by ring, pow_mul]
    norm_num
    ring
  have hV : ((3 / 2 : ℝ) ^ s) ≠ 0 := by positivity
  unfold gap
  rw [gapAlpha_r_acde, gapBeta_r_acde, hU]
  field_simp
  ring

theorem gap_r_acde_at_c0_ge (s delta : ℕ) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s
      ≤ gap s delta (2 * s) (s + 2) 0 (1 / ((3 / 2 : ℝ) ^ s) ^ 2) := by
  rw [gap_r_acde_at_c0]
  have hV : (0 : ℝ) < (3 / 2 : ℝ) ^ s := by positivity
  have h1 : (0 : ℝ) ≤ 1 / (3 / 2 : ℝ) ^ s := by positivity
  have h2 : (0 : ℝ) ≤ 2 / ((3 / 2 : ℝ) ^ s) ^ 2 := by positivity
  have e1 : (4 : ℝ) / (3 / 2 : ℝ) ^ s = 4 * (1 / (3 / 2 : ℝ) ^ s) := by ring
  have e2 : (3 : ℝ) / (3 / 2 : ℝ) ^ s = 3 * (1 / (3 / 2 : ℝ) ^ s) := by ring
  rw [e1, e2]
  linarith

end Fc012CorrectedStage7
