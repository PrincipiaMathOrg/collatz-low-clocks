import Collatz.Community.Ledger.RowZeroBallotTailW
import Collatz.Community.Ledger.RowZeroBallotTailA

/-! # The all-length row-zero ballot inequality (E), unconditionally

(E) of Ryan Sandford's findings n-d3a749fc5f for every `L > 3000`, with all analytic inputs
discharged: tailA (kelvinleung, RowZeroBallotTailA), tailW (RowZeroBallotTailW, following
joshuaalsalihi's plan), lowerM and the scale floor (desenyon, RowZeroBallotRotationLower /
RowZeroBallotUpperTailReduction), and the finite certificates (mali, RowZeroBallotBand).
This is a size bound on the row-zero part of the open StepOn Residual4 domain; it proves
no Step instance.
-/

namespace CollatzConjecture.RowZeroBallotAllLength

open Finset

theorem tailA_ballotRho : ∀ n : ℕ, 1493 ≤ n →
    RowZeroBallotConvolution.mass RowZeroBallotConvolution.A
      RowZeroRotationLower.ballotRho n ≤ (7/4) * RowZeroBallotConvolution.rate n := by
  intro n hn
  rw [← RowZeroBallotTailW.ρ_eq_ballotRho]
  exact RowZeroTailA.tailA n hn

/-- (E): `25·∑_{j<L-15} A j · W (L-16-j) ≤ 16·M L` for every `L > 3000`. -/
theorem ballot_inequality (L : ℕ) (hL : 3000 < L) :
    25 * (∑ j ∈ range (L-15), RowZeroBallotConvolution.A j * RowZeroBallotConvolution.W (L-16-j)) ≤
      16 * RowZeroBallotConvolution.M L :=
  RowZeroBallotTailW.inequality_of_tailA tailA_ballotRho L hL

end CollatzConjecture.RowZeroBallotAllLength

#print axioms CollatzConjecture.RowZeroBallotAllLength.ballot_inequality
