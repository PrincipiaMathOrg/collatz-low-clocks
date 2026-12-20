import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound

namespace CollatzConjecture.OneFamilySparse15280
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

open TriplingPaperOccupancyCensus OneFamilySparseDeadCylinder

def buyer (t : ℕ) : ℕ := 1902016522 + 1719926784*t

def owner : RequestRay := ⟨1107015, 995328, 2015262730, 1811939328⟩
def ownerCheck (r : RequestRay) : Bool := rawCheck 1902016522 1719926784 r || decide (r = owner)
def read (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (read p).all ownerCheck
def groupPass (g : List PackedChunk) := g.all chunkPass

theorem prepend {p : PackedChunk} {tail : List PackedChunk}
    (h : chunkPass p = true) (hs : groupPass tail = true) : groupPass (p :: tail) = true :=
  Bool.and_eq_true_iff.mpr ⟨h, hs⟩

private theorem owner_phase (j t : ℕ) (filing : parent owner j = buyer t) : t%256 = 176 := by
  change 2015262730 + 1811939328*j = 1902016522 + 1719926784*t at filing
  have reduced : 243*t = 16+256*j := by omega
  have eq : t+256*(56*t) = 176+256*(3+59*j) := by omega
  calc t%256 = (t+256*(56*t))%256 := by simp
       _ = (176+256*(3+59*j))%256 := congrArg (fun a : ℕ => a%256) eq
       _ = 176 := by simp

theorem phase_of_table (table : paperRequests.all ownerCheck = true)
    (t : ℕ) (live : S (buyer t)) : t%256 = 176 := by
  obtain ⟨r, mem, j, _, filing, _, guard⟩ := sparse_iff.mp live
  have ok := List.all_eq_true.mp table r mem
  simp only [ownerCheck, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with dead | rfl
  · have drop := OneFamilySparseDeadCylinder.sound dead
        (show parent r j = 1902016522+1719926784*t from filing)
    exact False.elim (Bool.noConfusion (drop.symm.trans guard))
  · exact owner_phase j t filing

#print axioms phase_of_table

end CollatzConjecture.OneFamilySparse15280
