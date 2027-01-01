import Collatz.Community.Ledger.OneFamilySparseSingleSurvivor
namespace CollatzConjecture.OneFamilySparseNineBinarySurvivors
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilySparseDeadCylinder OneFamilySparseSingleSurvivor
def screens : List (ℕ × ℕ × ℕ) := [
  (1597834, 4718592, 20472202),
  (2829322, 4718592, 875768842),
  (626842, 9437184, 44449763482),
  (81946, 18874368, 81946),
  (5008906, 18874368, 17218432522),
  (22683034, 37748736, 60431770),
  (22784122, 37748736, 20105111674),
  (29961370, 37748736, 294202522),
  (37362826, 37748736, 565845130)]

def checkRow (r : RequestRay) : Bool :=
  screens.all fun (b,d,e) => singleCheck b d e r
def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all checkRow
def passGroup (g : List PackedChunk) := g.all chunkPass
theorem prepend {p : PackedChunk} {ps : List PackedChunk} (ok : chunkPass p = true) (tail : passGroup ps = true) :
    passGroup (p::ps)=true := Bool.and_eq_true_iff.mpr ⟨ok,tail⟩
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000

end CollatzConjecture.OneFamilySparseNineBinarySurvivors
