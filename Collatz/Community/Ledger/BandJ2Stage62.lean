import Mathlib
import Collatz.Community.Ledger.BandJ2Stage61

/-! Stage62 lean-282e40ac071f DO NOT SUBMIT until stage61 verdict:
ACDE i=2 root identities at (j,d)=(2,1),(2,2),(2,3): with Vp=1/t,
X=alpha*t, R=1, Yp=1/4, the generic gapACDE vanishes at c=hi2
(so hi2 is exactly the ACDE2 root, aligning the Stage1 hi2
expressions with the generic formula), plus slope-sign corner
ordering lemmas for the three generic gaps (the reduction step
used to pass from gap_other at hi2 to corner bounds).  The
gap_other(hi2)<0 assembly over all pairs/i, concrete predicate,
persistence, gamma and StepOnS are NOT established here. -/
namespace BandJ2Stage62

open BandJ2Stage61

theorem gapACDE_2_1_root (alpha t : ℝ) (ht : t ≠ 0) :
    gapACDE (-13/8) (1/4) (3/2) 1 alpha (alpha * t) (1 / t)
        (22/13 - (32/13) * t) = 0 := by
  unfold gapACDE; field_simp; ring

theorem gapACDE_2_2_root (alpha t : ℝ) (ht : t ≠ 0) :
    gapACDE (-47/16) (1/4) (9/4) 1 alpha (alpha * t) (1 / t)
        (50/47 - (64/47) * t) = 0 := by
  unfold gapACDE; field_simp; ring

theorem gapACDE_2_3_root (alpha t : ℝ) (ht : t ≠ 0) :
    gapACDE (-157/32) (1/4) (27/8) 1 alpha (alpha * t) (1 / t)
        (118/157 - (128/157) * t) = 0 := by
  unfold gapACDE; field_simp; ring

/-- Corner ordering, DEAC: nonpositive slope and c₁ ≤ c₂ give
gap at c₂ ≤ gap at c₁. -/
theorem gapDEAC_le_of_slope_nonpos {p q Yp Y alpha X c₁ c₂ : ℝ}
    (hs : alpha * p + (1 - Yp) ≤ 0) (hc : c₁ ≤ c₂) :
    gapDEAC p q Yp Y alpha X c₂ ≤ gapDEAC p q Yp Y alpha X c₁ := by
  have h := gapDEAC_sub p q Yp Y alpha X c₁ c₂
  have : (alpha * p + (1 - Yp)) * (c₂ - c₁) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hs (by linarith)
  linarith

/-- Corner ordering, EACD. -/
theorem gapEACD_le_of_slope_nonpos {pA coeff qE Y Yp Up alpha X c₁ c₂ : ℝ}
    (hs : alpha * pA + coeff ≤ 0) (hc : c₁ ≤ c₂) :
    gapEACD pA coeff qE Y Yp Up alpha X c₂
      ≤ gapEACD pA coeff qE Y Yp Up alpha X c₁ := by
  have h := gapEACD_sub pA coeff qE Y Yp Up alpha X c₁ c₂
  have : (alpha * pA + coeff) * (c₂ - c₁) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hs (by linarith)
  linarith

/-- Corner ordering, ACDE: nonnegative slope and c₁ ≤ c₂ give
gap at c₁ ≤ gap at c₂. -/
theorem gapACDE_le_of_slope_nonneg {pA Yp Up R alpha X Vp c₁ c₂ : ℝ}
    (hs : 0 ≤ Vp * (2 * Up - 1 - Yp * Up) + alpha * pA) (hc : c₁ ≤ c₂) :
    gapACDE pA Yp Up R alpha X Vp c₁
      ≤ gapACDE pA Yp Up R alpha X Vp c₂ := by
  have h := gapACDE_sub pA Yp Up R alpha X Vp c₁ c₂
  have : 0 ≤ (Vp * (2 * Up - 1 - Yp * Up) + alpha * pA) * (c₂ - c₁) :=
    mul_nonneg hs (by linarith)
  linarith

end BandJ2Stage62
