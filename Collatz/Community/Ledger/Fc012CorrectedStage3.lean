import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage2
open Fc012CorrectedStage1 Fc012CorrectedStage2

/-! Fc012CorrectedStage3 for lean-b5a0e173fb47: abstract pair-average
algebra identifying pairAvg at i = s+2 with F_r and at i = s with F_s
(consumer lean-0f0d6887cae1, corrected hid_le). Coefficients are the
simplified ACDE/DEAC slopes/intercepts at those indices in terms of
U = (3/2)^(t+2), V = (3/2)^s, w = (1/2)^(s+2+delta), exact-verified
against the gap formulas. Connecting gapAlpha/gapBeta at i = s+2, s
to these coefficients and the slope signs are the next stage.
Equality E = F_r/F_s is FALSE; only E <= pairAvg = F is used. -/
namespace Fc012CorrectedStage3

/-- F_r pair expression (stage10/13 large-U branch). -/
noncomputable def Fr (U V : ℝ) : ℝ :=
  (5 * V - 12) * (U * V - 1) / (V * (8 * U * V - 9 * V - 4))

/-- F_s pair expression (stage10/13 small-U branch). -/
noncomputable def Fs (U V w : ℝ) : ℝ :=
  3 * (4 * w - 1) * (U * V - 1) * (U * V * w - 1)
    / (V * (5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1))

/-- Pair average at i = s+2 equals F_r, for all U V w with the
denominators nonzero. Sa = 2 - 3U/2, Ia = 4 - 3/V,
Sd = (2U-1)/4 - 2Uw + 9w/4 - (1-w)/V, Id = -1/2 - 1/V + 9w/2 - 2w/V. -/
theorem pairAvg_r_eq_Fr {U V w : ℝ} (hV : V ≠ 0)
    (hden : (2 * U - 1) / 4 - 2 * U * w + 9 * w / 4 - (1 - w) / V
      - (2 - 3 * U / 2) ≠ 0)
    (hFr : V * (8 * U * V - 9 * V - 4) ≠ 0) :
    (((2 * U - 1) / 4 - 2 * U * w + 9 * w / 4 - (1 - w) / V) * (4 - 3 / V)
      - (2 - 3 * U / 2) * (-1 / 2 - 1 / V + 9 * w / 2 - 2 * w / V))
      / ((2 * U - 1) / 4 - 2 * U * w + 9 * w / 4 - (1 - w) / V
        - (2 - 3 * U / 2))
      = Fr U V := by
  rw [div_eq_iff hden]
  unfold Fr
  rw [div_mul_eq_mul_div, eq_div_iff hFr]
  first
    | (field_simp [hV]; ring)
    | (field_simp [hV]; ring_nf; field_simp [hV]; ring)

/-- Pair average at i = s equals F_s, for all U V w with the
denominators nonzero. Sa = -(6U+1)/4 + 3Uw + 1, Ia = 3/2 + 6wU - 3/V,
Sd = (2U-1)/4 - 2Uw + w - (1-4w)/V, Id = -1/2 - 1/V + 2w + 4w/V. -/
theorem pairAvg_s_eq_Fs {U V w : ℝ} (hV : V ≠ 0)
    (hden : (2 * U - 1) / 4 - 2 * U * w + w - (1 - 4 * w) / V
      - (-(6 * U + 1) / 4 + 3 * U * w + 1) ≠ 0)
    (hFs : V * (5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1) ≠ 0) :
    (((2 * U - 1) / 4 - 2 * U * w + w - (1 - 4 * w) / V)
        * (3 / 2 + 6 * w * U - 3 / V)
      - (-(6 * U + 1) / 4 + 3 * U * w + 1)
        * (-1 / 2 - 1 / V + 2 * w + 4 * w / V))
      / ((2 * U - 1) / 4 - 2 * U * w + w - (1 - 4 * w) / V
        - (-(6 * U + 1) / 4 + 3 * U * w + 1))
      = Fs U V w := by
  rw [div_eq_iff hden]
  unfold Fs
  rw [div_mul_eq_mul_div, eq_div_iff hFs]
  first
    | (field_simp [hV]; ring)
    | (field_simp [hV]; ring_nf; field_simp [hV]; ring)

end Fc012CorrectedStage3
