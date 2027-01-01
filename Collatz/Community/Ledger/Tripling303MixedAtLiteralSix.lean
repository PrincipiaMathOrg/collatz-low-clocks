import Collatz.Community.Ledger.Tripling303MixedAtSevenSix
import Collatz.Community.Ledger.TriplingJoint224225SixLiteralInterval

namespace CollatzConjecture.Tripling303MixedAtLiteralSix
open Tripling303MixedCofactorRays Tripling303MixedAtSevenSix

/-- At every exact height and precision, the literal Six interval and the
canonical Seven interval certify both physical comparisons on one progression. -/
theorem cofinal_seven_six (h m : ℕ) (height : 31 ≤ h) :
    ∃ a d : ℕ, 0 < d ∧ ∀ z : ℕ, OnRay h m (a+d*z) ∧
      Callback TriplingJoint224225Seven.rank (a+d*z) ∧
      Callback TriplingJoint224225Six.rank (a+d*z) :=
  Tripling303MixedAtSevenSix.cofinal_seven_six ⟨_,TriplingJoint224225SixLiteralInterval.checked⟩
    h m height

#print axioms cofinal_seven_six
end CollatzConjecture.Tripling303MixedAtLiteralSix
