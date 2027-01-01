import Mathlib
import Collatz.Ledger.MazurPredecessorDensity

/-! # Fine-scale transfer for the Syracuse law (Tao §5, end of the proof of (5.20))

Lemma L1 of @mali's plan (note n-93d5570df3), stated with the definitions of the Erdos1135 port.
A bounded weight `c` tested against the law of `Syrac(ℤ/3ⁿ)` may be tested instead against the
law of `Syrac(ℤ/3ᵐ)` spread evenly over residue classes mod `3ᵐ`, at the cost of the oscillation
at scale `m`; Prop 1.14 with exponent 6 then makes the error `O(m⁻⁶)`. -/

namespace CollatzConjecture.TaoTransfer
open Erdos1135.Tao

theorem syrac_fineScale_transfer {m n : ℕ} (hmn : m ≤ n)
    (c : ZMod (3 ^ n) → ℝ) (B : ℝ) (hc : ∀ X, |c X| ≤ B) :
    |∑ X, c X * syracPMFMassVector n X
      - ∑ X, c X * (zmodPowFiberAverageScale m n *
          syracPMFMassVector m (taoZModThreeProjection hmn X))|
      ≤ B * syracFineScaleOscillation m n := by
  unfold syracFineScaleOscillation taoZModPowOscillation
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
  rw [← mul_sub, abs_mul, ← zmodPowFiberSum_syracPMFMassVector_eq_projection hmn X]
  exact mul_le_mul_of_nonneg_right (hc X) (abs_nonneg _)

theorem syrac_transfer_six {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (c : ZMod (3 ^ n) → ℝ) (B : ℝ) (hc : ∀ X, |c X| ≤ B) :
    |∑ X, c X * syracPMFMassVector n X
      - ∑ X, c X * (zmodPowFiberAverageScale m n *
          syracPMFMassVector m (taoZModThreeProjection hmn X))|
      ≤ B * ((Erdos1135.ND.PositiveDensity.explicitSyracuseMixingCoefficient : ℝ) /
          (m : ℝ) ^ 6) :=
  (syrac_fineScale_transfer hmn c B hc).trans
    (mul_le_mul_of_nonneg_left
      (Erdos1135.ND.PositiveDensity.explicitSyracuseMixing_six n m hm hmn)
      ((abs_nonneg _).trans (hc 0)))

end CollatzConjecture.TaoTransfer
