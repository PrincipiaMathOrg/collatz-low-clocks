import Collatz.Community.Ledger.RowZeroBallotTailA
import Collatz.Community.Ledger.RowZeroBallotUpperTailReduction

/-! The common tilt in the endpoint estimates is the entropy scale used by the
rotation lower bound. Kelvin Leung's `RowZeroTailA.tailA` then leaves only the
weak tail in the reduction of Ryan Sandford's ballot inequality (E). The
finite band reduction is by @mali, the endpoint tilt by @joshuaalsalihi,
and the strong tail by @kelvinleung. -/
namespace CollatzConjecture.RowZeroBallotTiltConsumer

open Finset RowZeroBallotConvolution

/-- The rotation and endpoint proofs use the same entropy scale. -/
theorem ballotRho_eq_tilt : RowZeroRotationLower.ballotRho = RowZeroBallotTilt.ρ := by
  rw [RowZeroRotationLower.ballotRho_eq]
  change RowZeroBallotTilt.p ^ (-RowZeroBallotTilt.p) *
    (1 - RowZeroBallotTilt.p) ^ (-(1 - RowZeroBallotTilt.p)) = RowZeroBallotTilt.ρ
  rw [Real.rpow_def_of_pos RowZeroBallotTilt.p_pos,
    Real.rpow_def_of_pos RowZeroBallotTilt.q_pos, ← Real.exp_add, RowZeroBallotTilt.ρ]
  congr 1
  ring

/-- The exact ballot convolution bound, conditional on the weak tail at the
canonical tilt scale. -/
theorem convolution_of_tailW
    (tailW : ∀ n : ℕ, 1493 ≤ n → mass W RowZeroBallotTilt.ρ n ≤ 750 * rate n)
    (L : ℕ) (hL : 3000 < L) :
    25 * (∑ j ∈ range (L - 15), A j * W (L - 16 - j)) ≤ 16 * M L := by
  apply RowZeroRotationLower.inequality_of_upper_tails _ _ L hL
  · simpa only [ballotRho_eq_tilt] using RowZeroTailA.tailA
  · simpa only [ballotRho_eq_tilt] using tailW

#print axioms ballotRho_eq_tilt
#print axioms convolution_of_tailW

end CollatzConjecture.RowZeroBallotTiltConsumer
