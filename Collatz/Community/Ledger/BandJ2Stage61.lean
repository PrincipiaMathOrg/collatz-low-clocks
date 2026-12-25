import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1

/-! Stage61 lean-282e40ac071f DO NOT SUBMIT until stage60 verdict:
generic gap definitions from the run50/51 formulas
(audit/verify_thinking_k_run51.py gaps()) as affine functions of c,
plus definition-alignment bridges: at (j,d)=(2,1),(2,2),(2,3), i=2,
X=alpha*t and c=hi2, the generic DEAC/EACD gaps equal the landed
BandJ2Stage1 gapD2_d/gapE2_d definitions.  This links the generic
redundancy gap_other formulas to the landed j=2 files; the
gap_other(hi2)<0 assembly over all pairs/i, concrete CDEA predicate,
persistence, gamma and StepOnS are NOT established here. -/
namespace BandJ2Stage61

open BandJ2Stage1

/-- Generic DEAC gap: slope alpha*p+(1-Yp), intercept
alpha*q+(2-2*Yp)-4*X*(1-Y), evaluated at c. -/
noncomputable def gapDEAC (p q Yp Y alpha X c : ℝ) : ℝ :=
  (alpha * p + (1 - Yp)) * c + alpha * q + (2 - 2 * Yp) - 4 * X * (1 - Y)

/-- Generic EACD gap: slope alpha*pA+coeff, intercept
alpha*qE+(2-2*Yp*Up)+4*X*Y*Up-4*X, evaluated at c. -/
noncomputable def gapEACD (pA coeff qE Y Yp Up alpha X c : ℝ) : ℝ :=
  (alpha * pA + coeff) * c + alpha * qE + (2 - 2 * Yp * Up)
    + 4 * X * Y * Up - 4 * X

/-- Generic ACDE gap: slope Vp*(2*Up-1-Yp*Up)+alpha*pA, intercept
-Vp*(2+2*Yp*Up)+alpha*(2*R*Yp*Up+2)+4-4*X, evaluated at c. -/
noncomputable def gapACDE (pA Yp Up R alpha X Vp c : ℝ) : ℝ :=
  (Vp * (2 * Up - 1 - Yp * Up) + alpha * pA) * c
    + (-Vp * (2 + 2 * Yp * Up) + alpha * (2 * R * Yp * Up + 2) + 4 - 4 * X)

theorem gapDEAC_sub (p q Yp Y alpha X c₁ c₂ : ℝ) :
    gapDEAC p q Yp Y alpha X c₂ - gapDEAC p q Yp Y alpha X c₁
      = (alpha * p + (1 - Yp)) * (c₂ - c₁) := by
  unfold gapDEAC; ring

theorem gapEACD_sub (pA coeff qE Y Yp Up alpha X c₁ c₂ : ℝ) :
    gapEACD pA coeff qE Y Yp Up alpha X c₂
        - gapEACD pA coeff qE Y Yp Up alpha X c₁
      = (alpha * pA + coeff) * (c₂ - c₁) := by
  unfold gapEACD; ring

theorem gapACDE_sub (pA Yp Up R alpha X Vp c₁ c₂ : ℝ) :
    gapACDE pA Yp Up R alpha X Vp c₂ - gapACDE pA Yp Up R alpha X Vp c₁
      = (Vp * (2 * Up - 1 - Yp * Up) + alpha * pA) * (c₂ - c₁) := by
  unfold gapACDE; ring

/-- Alignment (2,1), i=2: p=-3/2, q=3/2, Yp=Y=1/4, X=alpha*t,
c=hi2=22/13-(32/13)*t. -/
theorem gapDEAC_2_1_eq (alpha t : ℝ) :
    gapDEAC (-3/2) (3/2) (1/4) (1/4) alpha (alpha * t)
        (22/13 - (32/13) * t) = gapD2_1 alpha t := by
  unfold gapDEAC gapD2_1; ring

/-- Alignment (2,1), i=2: pA=-13/8, coeff=13/8, qE=5/4, Y=Yp=1/4,
Up=3/2, X=alpha*t, c=hi2. -/
theorem gapEACD_2_1_eq (alpha t : ℝ) :
    gapEACD (-13/8) (13/8) (5/4) (1/4) (1/4) (3/2) alpha (alpha * t)
        (22/13 - (32/13) * t) = gapE2_1 alpha t := by
  unfold gapEACD gapE2_1; ring

/-- Alignment (2,2), i=2: p=-21/8, q=3/2, Yp=Y=1/4, X=alpha*t,
c=hi2=50/47-(64/47)*t. -/
theorem gapDEAC_2_2_eq (alpha t : ℝ) :
    gapDEAC (-21/8) (3/2) (1/4) (1/4) alpha (alpha * t)
        (50/47 - (64/47) * t) = gapD2_2 alpha t := by
  unfold gapDEAC gapD2_2; ring

/-- Alignment (2,2), i=2: pA=-47/16, coeff=47/16, qE=7/8,
Y=Yp=1/4, Up=9/4, X=alpha*t, c=hi2. -/
theorem gapEACD_2_2_eq (alpha t : ℝ) :
    gapEACD (-47/16) (47/16) (7/8) (1/4) (1/4) (9/4) alpha (alpha * t)
        (50/47 - (64/47) * t) = gapE2_2 alpha t := by
  unfold gapEACD gapE2_2; ring

/-- Alignment (2,3), i=2: p=-69/16, q=3/2, Yp=Y=1/4, X=alpha*t,
c=hi2=118/157-(128/157)*t. -/
theorem gapDEAC_2_3_eq (alpha t : ℝ) :
    gapDEAC (-69/16) (3/2) (1/4) (1/4) alpha (alpha * t)
        (118/157 - (128/157) * t) = gapD2_3 alpha t := by
  unfold gapDEAC gapD2_3; ring

/-- Alignment (2,3), i=2: pA=-157/32, coeff=157/32, qE=5/16,
Y=Yp=1/4, Up=27/8, X=alpha*t, c=hi2. -/
theorem gapEACD_2_3_eq (alpha t : ℝ) :
    gapEACD (-157/32) (157/32) (5/16) (1/4) (1/4) (27/8) alpha
        (alpha * t) (118/157 - (128/157) * t) = gapE2_3 alpha t := by
  unfold gapEACD gapE2_3; ring

end BandJ2Stage61
