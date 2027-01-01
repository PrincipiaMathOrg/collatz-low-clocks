import Collatz.Community.Ledger.OneFamilySparse13518OwnerOnly
namespace CollatzConjecture.OneFamilySparse13518Trit
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparse13518Owner OneFamilySparse13518Rails
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

private theorem dead {a s h : ℕ} (ok : OneFamilySparseDeadCylinder.contracts a s h a s=true)
    (room : h≤Nat.size a) (k : ℕ) :
    drops (a+s*k) (Nat.size (a+s*k)) (a+s*k)=true :=
  drops_mono _ _ h _ (room.trans (Nat.size_le_size (Nat.le_add_right a _)))
    (OneFamilySparseDeadCylinder.contracts_sound _ _ _ _ _ ok k)

theorem phase (t : ℕ) (live : S (buyer t)) : t%4=2 := by
  have stay := only_owner t live
  by_contra h
  by_cases odd : t%2=1
  · have drop := dead (a:=1117087) (s:=995328) (h:=12) (by decide +kernel) (by decide +kernel) (t/2)
    have eq : source nominal t=1117087+995328*(t/2) := by dsimp [source,nominal]; omega
    rw [eq] at stay
    exact Bool.noConfusion (stay.symm.trans drop)
  · have drop := dead (a:=619423) (s:=1990656) (h:=13) (by decide +kernel) (by decide +kernel) (t/4)
    have eq : source nominal t=619423+1990656*(t/4) := by dsimp [source,nominal]; omega
    rw [eq] at stay
    exact Bool.noConfusion (stay.symm.trans drop)

#print axioms phase
end CollatzConjecture.OneFamilySparse13518Trit
