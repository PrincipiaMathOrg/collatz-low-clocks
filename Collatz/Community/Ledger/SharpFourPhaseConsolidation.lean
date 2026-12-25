import Mathlib

/- Q(B) 4-phase optimality, STAGE 4: consolidation algebra
(lean-a1ad7c370e95 sharp c, thinking-e; paper n-c2c89c576a).
Abstract exact arithmetic only: for affine segments X=(P,f),
G=(Q,h), splitting X around G satisfies
  beta(XGX)-beta(XXG) = (1-P)*(1-Q)*(f-h),
  beta(XGX)-beta(GXX) = -P*(beta(XGX)-beta(XXG)),
so for P >= 0 one merge direction does not decrease the value.
The block-count induction, local-opt enumeration, optimality
statement, and any Q(B)/ChartAsk or Collatz conclusion are NOT
established here. -/

namespace SharpFourPhaseConsolidation

def aff (P f x : ℝ) : ℝ := P * x + (1 - P) * f

theorem aff_self_comp (P f x : ℝ) :
    aff P f (aff P f x) = aff (P ^ 2) f x := by
  unfold aff
  ring

theorem consolidation_diff (P Q f h x : ℝ) :
    aff P f (aff Q h (aff P f x)) - aff Q h (aff (P ^ 2) f x)
      = (1 - P) * (1 - Q) * (f - h) := by
  unfold aff
  ring

theorem consolidation_other (P Q f h x : ℝ) :
    aff P f (aff Q h (aff P f x)) - aff (P ^ 2) f (aff Q h x)
      = -P * ((1 - P) * (1 - Q) * (f - h)) := by
  unfold aff
  ring

theorem consolidation_merge (P Q f h x : ℝ) (hP : 0 ≤ P) :
    aff Q h (aff (P ^ 2) f x) ≤ aff P f (aff Q h (aff P f x))
    ∨ aff (P ^ 2) f (aff Q h x) ≤ aff P f (aff Q h (aff P f x)) := by
  by_cases hsign : 0 ≤ (1 - P) * (1 - Q) * (f - h)
  · left
    have := consolidation_diff P Q f h x
    linarith
  · right
    have h1 := consolidation_other P Q f h x
    push_neg at hsign
    have h2 : (0 : ℝ) ≤ -P * ((1 - P) * (1 - Q) * (f - h)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (le_of_lt hsign)
    linarith

end SharpFourPhaseConsolidation
