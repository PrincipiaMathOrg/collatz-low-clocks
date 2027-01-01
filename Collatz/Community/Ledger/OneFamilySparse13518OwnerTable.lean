import Collatz.Community.Ledger.OneFamilySparseDeadCylinder
namespace CollatzConjecture.OneFamilySparse13518Owner
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilySparseDeadCylinder
def nominal : RequestRay := ⟨619423,497664,634290058,509607936⟩
def sibling : RequestRay := ⟨619423,497664,367066,294912⟩
def originalCheck (r : RequestRay) := rawCheck 634290058 509607936 r || decide (r=nominal)
def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all originalCheck
def passGroup (g : List PackedChunk) := g.all chunkPass
theorem prepend {p : PackedChunk} {ps : List PackedChunk} (ok : chunkPass p = true) (tail : passGroup ps = true) :
    passGroup (p::ps)=true := Bool.and_eq_true_iff.mpr ⟨ok,tail⟩
end CollatzConjecture.OneFamilySparse13518Owner
