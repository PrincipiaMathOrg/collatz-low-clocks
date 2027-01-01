import Collatz.Community.Ledger.MixedBundleTrajectory
import Collatz.Community.Ledger.PureOriginalClassPayments
import Collatz.Community.Ledger.SeparateWalletCriterion

namespace CollatzConjecture.PureOriginalUpperCutoff
open Function TriplingNineStackedThree EvenCoverActualParent CommonRankMixedCentre
open private upper from Collatz.Community.Ledger.CommonRankIndependentWall

private theorem originalPrice (t : ℕ) : W (B t) = 81000 * B t := by
  have shape : PureOriginalClassLift.originalClass t 0 = B t := by
    unfold PureOriginalClassLift.originalClass MixedLateSquare.source
      MixedBundleTrajectory.B MixedBundleTrajectory.a MixedLateSquare.grade B a
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    congr 2 <;> omega
  simpa only [shape] using PureOriginalClassPayments.original_price t 0

/-- Every prepared pure upper value exceeds the original actual caller wallet. -/
theorem exceeds (t j : ℕ) (early : j ≤ a t) :
    W (B t) < cost * shortcutStep^[j] (9 * B t - 1) := by
  have above := (upper t j early).1
  have costBound : 81000 ≤ cost := by decide +kernel
  have costPositive : 0 < cost := by decide +kernel
  rw [originalPrice]
  exact (Nat.mul_le_mul_right (B t) costBound).trans_lt
    (Nat.mul_lt_mul_of_pos_left above costPositive)

/-- The direct ordinary arm is false throughout the pure mixed family. -/
theorem originalUpperFalse (t : ℕ) :
    SeparateWalletCriterion.arm (B t) (9 * B t - 1) = false := by
  have four : 4 ≤ a t := by unfold a; omega
  have expense : (12:ℕ) < 2 ^ a t :=
    (show (12:ℕ)<2^4 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) four)
  have pos : 0 < B t := Nat.sub_pos_of_lt expense
  have above : B t < 2 ^ a t := by unfold B; omega
  have log : (B t).log2 < a t := (Nat.log2_lt (by omega)).2 above
  have cutoff : max 768 (B t).log2 ≤ a t := by unfold a at *; omega
  cases found : SeparateWalletCriterion.arm (B t) (9 * B t - 1) with
  | false => rfl
  | true =>
    obtain ⟨j, before, _, affordable⟩ := (SeparateWalletCriterion.arm_iff _ _).1 found
    exact False.elim ((not_lt_of_ge affordable) (exceeds t j (before.trans cutoff)))

#print axioms exceeds
#print axioms originalUpperFalse
end CollatzConjecture.PureOriginalUpperCutoff
