import Collatz.Community.Ledger.SparseMixedPurchase

/-! Generalised Mixed: the lower arm may reach a cheap value at any time, not
only at clock 81. `Small B` together with a short upper arm pays every sparse `B`. -/
namespace CollatzConjecture.GeneralisedMixedPaid
open Function
open OneFamilyChainEndToEnd (V label_iterate)
open TriplingMersenneSupport (S paperRequests)
open TriplingOneFamilySparseRequests (rank_at_sparse)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)

/-- A cheap descendant of `B` at some time, and a cheap ancestor of `9B-1`. -/
def GMixed (B : ℕ) : Prop :=
  Small B ∧ ∃ y g, 0<y ∧ 196609*y<B ∧ shortcutStep^[g] y=9*B-1

/-- The clock-81 `Mixed` condition is the special case `i = 81`. -/
theorem gmixed_of_mixed {B : ℕ} (m : SparseReverseClock.Mixed B) : GMixed B := by
  obtain ⟨p,c,y,g,yp,yc,hy⟩ := m
  exact ⟨⟨81,p,c.le⟩,y,g,yp,yc,hy⟩

/-- Cashing both arms in the sparse interval pays `B`. -/
theorem paid {B : ℕ} (mem : S B) (gm : GMixed B) : Paid B := by
  intro P inv below
  have price : V B=B := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) mem
  have cash : ∀ x, 0<x → 196609*x≤B → (P x ↔ P 1) := fun x xp c =>
    TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp (c.trans_eq price.symm)
  obtain ⟨⟨i,ip,ic⟩,y,g,yp,yc,hy⟩ := gm
  have left : P B ↔ P 1 := (label_iterate inv i B).trans (cash _ ip ic)
  have arm : P y ↔ P (9*B-1) := by
    have a := label_iterate inv g y
    rwa [hy] at a
  exact left.trans ((cash y yp yc.le).symm.trans arm)

theorem paid_of_mixed {B : ℕ} (mem : S B) (m : SparseReverseClock.Mixed B) : Paid B :=
  paid mem (gmixed_of_mixed m)

/-- The sparse remainder of `SparseMixedPurchase` may drop every generalised Mixed `B`. -/
def Remaining : Prop := ∀ b,0<b → S b → ¬Row314ReverseTernary.PairSmall 196609 b →
  ¬GMixed b → ¬SparseGate881Blocks.Lane b → ¬SparseMixedPurchase.Lane b → Paid b

theorem collatz_iff : (∀ n, 0<n → ReachesOne n) ↔ Remaining := by
  rw [SparseMixedPurchase.collatz_iff]
  constructor
  · exact fun f b p s a gm e l => f b p s a (fun m => gm (gmixed_of_mixed m)) e l
  intro f b p s a c e l
  by_cases gm : GMixed b
  · exact paid s gm
  exact f b p s a gm e l

#print axioms gmixed_of_mixed
#print axioms paid
#print axioms paid_of_mixed
#print axioms collatz_iff
end CollatzConjecture.GeneralisedMixedPaid
