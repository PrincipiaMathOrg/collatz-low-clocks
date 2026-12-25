import Mathlib
import Collatz.Community.Ledger.BandJ2Stage62

/-! Stage63 lean-282e40ac071f DO NOT SUBMIT until stage62 verdict:
strict corner ordering for the three generic gaps, and root-sign
identities: a generic gap at c equals its slope times (c - root)
whenever it vanishes at root.  The gap_other(hi2)<0 assembly over
all pairs/i, concrete predicate, persistence, gamma and StepOnS
are NOT established here. -/
namespace BandJ2Stage63

open BandJ2Stage61

theorem gapDEAC_lt_of_slope_neg {p q Yp Y alpha X c₁ c₂ : ℝ}
    (hs : alpha * p + (1 - Yp) < 0) (hc : c₁ < c₂) :
    gapDEAC p q Yp Y alpha X c₂ < gapDEAC p q Yp Y alpha X c₁ := by
  have h := gapDEAC_sub p q Yp Y alpha X c₁ c₂
  have : (alpha * p + (1 - Yp)) * (c₂ - c₁) < 0 :=
    mul_neg_of_neg_of_pos hs (by linarith)
  linarith

theorem gapEACD_lt_of_slope_neg {pA coeff qE Y Yp Up alpha X c₁ c₂ : ℝ}
    (hs : alpha * pA + coeff < 0) (hc : c₁ < c₂) :
    gapEACD pA coeff qE Y Yp Up alpha X c₂
      < gapEACD pA coeff qE Y Yp Up alpha X c₁ := by
  have h := gapEACD_sub pA coeff qE Y Yp Up alpha X c₁ c₂
  have : (alpha * pA + coeff) * (c₂ - c₁) < 0 :=
    mul_neg_of_neg_of_pos hs (by linarith)
  linarith

theorem gapACDE_lt_of_slope_pos {pA Yp Up R alpha X Vp c₁ c₂ : ℝ}
    (hs : 0 < Vp * (2 * Up - 1 - Yp * Up) + alpha * pA) (hc : c₁ < c₂) :
    gapACDE pA Yp Up R alpha X Vp c₁
      < gapACDE pA Yp Up R alpha X Vp c₂ := by
  have h := gapACDE_sub pA Yp Up R alpha X Vp c₁ c₂
  have : 0 < (Vp * (2 * Up - 1 - Yp * Up) + alpha * pA) * (c₂ - c₁) :=
    mul_pos hs (by linarith)
  linarith

theorem gapDEAC_eq_slope_mul_sub_root {p q Yp Y alpha X root c : ℝ}
    (hroot : gapDEAC p q Yp Y alpha X root = 0) :
    gapDEAC p q Yp Y alpha X c
      = (alpha * p + (1 - Yp)) * (c - root) := by
  have h := gapDEAC_sub p q Yp Y alpha X root c
  linarith

theorem gapEACD_eq_slope_mul_sub_root
    {pA coeff qE Y Yp Up alpha X root c : ℝ}
    (hroot : gapEACD pA coeff qE Y Yp Up alpha X root = 0) :
    gapEACD pA coeff qE Y Yp Up alpha X c
      = (alpha * pA + coeff) * (c - root) := by
  have h := gapEACD_sub pA coeff qE Y Yp Up alpha X root c
  linarith

theorem gapACDE_eq_slope_mul_sub_root
    {pA Yp Up R alpha X Vp root c : ℝ}
    (hroot : gapACDE pA Yp Up R alpha X Vp root = 0) :
    gapACDE pA Yp Up R alpha X Vp c
      = (Vp * (2 * Up - 1 - Yp * Up) + alpha * pA) * (c - root) := by
  have h := gapACDE_sub pA Yp Up R alpha X Vp root c
  linarith

end BandJ2Stage63
