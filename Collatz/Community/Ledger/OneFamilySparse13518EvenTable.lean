import Collatz.Community.Ledger.OneFamilySparseDeadCylinder
namespace CollatzConjecture.OneFamilySparse13518Even
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilySparseDeadCylinder
def originalCheck := rawCheck 1143897994 1019215872
def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all originalCheck
def passGroup (g : List PackedChunk) := g.all chunkPass
theorem prepend {p : PackedChunk} {ps : List PackedChunk} (ok : chunkPass p = true) (tail : passGroup ps = true) :
    passGroup (p::ps)=true := Bool.and_eq_true_iff.mpr ⟨ok,tail⟩
end CollatzConjecture.OneFamilySparse13518Even
