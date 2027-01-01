import Collatz.Community.Ledger.OneFamilySparse7461ThreeIssuers

namespace CollatzConjecture.OneFamilySparse7461OwnerAtEight
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparse7461ThreeIssuers OneFamilySparse2828PoleScreen
set_option maxRecDepth 12000
set_option maxHeartbeats 400000

def owner (w : ℕ) := 115624127167+130459631616*w

/-- If the literal buyer issues anywhere on W divisible by 256, its authentic row
7461 source survives every step up to its own bit size. -/
theorem retained (w k : ℕ) (phase : w=154+256*k) (live : S (buyer w)) :
    drops (owner w) (Nat.size (owner w)) (owner w)=false := by
  obtain ⟨r,mem,t,_,filed,_,keep⟩ := sparse_iff.mp live
  have bound : parent r t= (17779919492458+20061226008576*154)+(20061226008576*256)*k := by
    rw [filed,phase];unfold buyer;ring
  have poss := only_issuers mem filed
  simp only [issuers,List.mem_cons,List.not_mem_nil,or_false] at poss
  rcases poss with rfl|rfl|rfl
  · have dead := soundAtClock (limit:=64) (by decide +kernel) bound
    simp_all
  · have dead := soundAtClock (limit:=64) (by decide +kernel) bound
    simp_all
  · change 131433130+76527504*t=17779919492458+20061226008576*w at filed
    have eqt : t=232332+262144*w := by omega
    have eqs : source ⟨854719,497664,131433130,76527504⟩ t=owner w := by
      rw [eqt];unfold source owner;ring
    rwa [eqs] at keep
#print axioms retained
end CollatzConjecture.OneFamilySparse7461OwnerAtEight
