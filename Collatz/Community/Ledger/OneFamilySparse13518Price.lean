import Collatz.Community.Ledger.OneFamilySparse13518OwnerOnly
namespace CollatzConjecture.OneFamilySparse13518Trit
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparse13518Owner OneFamilySparse13518Rails
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem strict_price (t : ℕ) : V (donor t)<V (buyer t) := by
  have lt : donor t < buyer t := by dsimp [donor,buyer]; omega
  by_cases sp : S (buyer t)
  · have low : S (donor t) := by
      change S (parent sibling t)
      apply sparse_of_request registered (by decide : 0<sibling.parentStride)
      · dsimp [parent,sibling]; omega
      · exact only_owner t sp
    have pd : V (donor t)=donor t := rank_at_sparse (K:=196609) low
    have pb : V (buyer t)=buyer t := rank_at_sparse (K:=196609) sp
    rw [pd,pb]
    exact lt
  · change ¬ sparse Nat.size paperRequests (buyer t)=true at sp
    have fee : V (buyer t)=9*196609*buyer t := by simp [V,rank,sp]
    rw [fee]; unfold V rank
    split <;> omega

#print axioms strict_price
end CollatzConjecture.OneFamilySparse13518Trit
