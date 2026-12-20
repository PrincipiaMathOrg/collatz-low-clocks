import Collatz.Community.Ledger.OneFamilySparseDeadCylinder

namespace CollatzConjecture.OneFamilySparseTenBand
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilySparseDeadCylinder

def exceptional : List RequestRay := [
  ⟨162983067, 107495424, 22505367443338, 14843406974976⟩,
  ⟨198814875, 107495424, 27453169768330, 14843406974976⟩,
  ⟨187537179, 107495424, 34527865765258, 19791209299968⟩,
  ⟨113994523, 107495424, 22412235390346, 21134460321792⟩,
  ⟨2384852095, 1289945088, 292720100441482, 158329674399744⟩,
  ⟨1661904667, 1289945088, 326743752981898, 253613523861504⟩]

def checkRay (r : RequestRay) : Bool :=
  decide (81*r.parentBase ≤ 8388608*r.sourceBase ∧
    81*r.parentStride ≤ 8388608*r.sourceStride) || decide (r ∈ exceptional)

theorem cheap_or_six (r : RequestRay) (good : checkRay r = true) (j : ℕ) :
    81*parent r j ≤ 8388608*source r j ∨ r ∈ exceptional := by
  rcases (Bool.or_eq_true _ _).mp good with small | named
  · obtain ⟨base, stride⟩ := of_decide_eq_true small
    left
    change 81*(r.parentBase+r.parentStride*j) ≤ 8388608*(r.sourceBase+r.sourceStride*j)
    simpa only [Nat.mul_add, ← Nat.mul_assoc] using Nat.add_le_add base (Nat.mul_le_mul_right j stride)
  · exact Or.inr (of_decide_eq_true named)

def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all checkRay
def passGroup (g : List PackedChunk) := g.all chunkPass
theorem prepend {p : PackedChunk} {ps : List PackedChunk} (ok : chunkPass p = true)
    (tail : passGroup ps = true) : passGroup (p::ps)=true := Bool.and_eq_true_iff.mpr ⟨ok,tail⟩

#print axioms cheap_or_six
end CollatzConjecture.OneFamilySparseTenBand
