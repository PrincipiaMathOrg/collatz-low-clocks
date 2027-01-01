import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OriginalSparseSharpPriceCheck

open TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyPaperRequestBounds (decodeChunk)

def sharpOK (r : RequestRay) : Bool :=
  decide (r.parentBase ≤ 196608*r.sourceBase+212362 ∧
    r.parentStride ≤ 196608*r.sourceStride)

def sharpChunk (c : Nat × Nat × String) : Bool := (decodeChunk c).all sharpOK
def checkAt (i : Nat) : Bool := sharpChunk (chunks[i]!)


/-- At an actual chunk index the executable checker reads that canonical chunk. -/
theorem checkAt_eq {i : ℕ} (hi : i < chunks.length) :
    checkAt i = sharpChunk (chunks[i]'hi) := by
  unfold checkAt
  rw [getElem!_pos chunks i hi]

#print axioms checkAt_eq

end CollatzConjecture.OriginalSparseSharpPriceCheck
