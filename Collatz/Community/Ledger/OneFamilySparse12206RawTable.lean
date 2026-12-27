import Collatz.Community.Ledger.OneFamilySparseDeadCylinder
namespace CollatzConjecture.OneFamilySparse12206RawCensus
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilySparseDeadCylinder
def survivor : RequestRay := ⟨705279,497664,2166617242,1528823808⟩
def alternate : RequestRay := ⟨4615419,2985984,29874189466,19327352832⟩
def checkRow (r : RequestRay) : Bool :=
  (decide (r=survivor) || decide (r=alternate)) || OneFamilySparseDeadCylinder.rawCheck 2166617242 1528823808 r
def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all checkRow
def passGroup (g : List PackedChunk) := g.all chunkPass
theorem prepend {p : PackedChunk} {ps : List PackedChunk} (ok : chunkPass p = true) (tail : passGroup ps = true) :
    passGroup (p::ps)=true := Bool.and_eq_true_iff.mpr ⟨ok,tail⟩
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000


end CollatzConjecture.OneFamilySparse12206RawCensus
