import Collatz.Community.Ledger.OneFamilySparseDeadCylinder
namespace CollatzConjecture.OneFamilySparse15063
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilySparseDeadCylinder
def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all allowed
def passGroup (g : List PackedChunk) := g.all chunkPass
theorem prepend {p : PackedChunk} {ps : List PackedChunk} (ok : chunkPass p = true) (tail : passGroup ps = true) :
    passGroup (p::ps)=true := Bool.and_eq_true_iff.mpr ⟨ok,tail⟩
end CollatzConjecture.OneFamilySparse15063
