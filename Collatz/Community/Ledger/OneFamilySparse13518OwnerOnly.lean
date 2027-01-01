import Collatz.Community.Ledger.OneFamilySparse13518Registration
namespace CollatzConjecture.OneFamilySparse13518Trit
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparse13518Owner OneFamilySparse13518Rails
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem only_owner (t : ℕ) (sp : S (buyer t)) :
    drops (source nominal t) (Nat.size (source nominal t)) (source nominal t)=false := by
  obtain ⟨r,mem,v,_,filing,_,live⟩ := sparse_iff.mp sp
  have ok := List.all_eq_true.mp catalogue r mem
  simp only [originalCheck,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with dead | rfl
  · have eq : parent r v=634290058+509607936*t := filing
    have drop := OneFamilySparseDeadCylinder.sound dead eq
    exact False.elim (Bool.noConfusion (drop.symm.trans live))
  · have same : v=t := by dsimp [parent,nominal,buyer] at filing; omega
    exact same ▸ live

#print axioms only_owner
end CollatzConjecture.OneFamilySparse13518Trit
