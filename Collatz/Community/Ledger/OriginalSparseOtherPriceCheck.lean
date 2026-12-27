import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! The per-row test for the price bound `185000` on every paper row other than the two sharp
rows 18717 and 18808 (part lean-2376951398c9, note n-57d4c4317c). The two rows are written out;
the chunk checker reads one canonical compressed chunk through
`OneFamilyPaperRequestBounds.decodeChunk`. -/

namespace CollatzConjecture.OriginalSparseOtherPriceCheck

open TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyPaperRequestBounds (decodeChunk)

/-- A row passes when it is one of the two sharp rows, or both of its coefficients cost at
most `185000` times the source coefficient. -/
def otherOK (r : RequestRay) : Bool :=
  decide (r = ⟨113994523, 107495424, 22412235390346, 21134460321792⟩) ||
    decide (r = ⟨1661904667, 1289945088, 326743752981898, 253613523861504⟩) ||
    decide (r.parentBase ≤ 185000*r.sourceBase ∧ r.parentStride ≤ 185000*r.sourceStride)

def otherChunk (c : Nat × Nat × String) : Bool := (decodeChunk c).all otherOK

def otherAt (i : Nat) : Bool := otherChunk (chunks[i]!)

/-- At an actual chunk index the executable checker reads that canonical chunk. -/
theorem otherAt_eq {i : ℕ} (hi : i < chunks.length) :
    otherAt i = otherChunk (chunks[i]'hi) := by
  unfold otherAt
  rw [getElem!_pos chunks i hi]

#print axioms otherAt_eq

end CollatzConjecture.OriginalSparseOtherPriceCheck
