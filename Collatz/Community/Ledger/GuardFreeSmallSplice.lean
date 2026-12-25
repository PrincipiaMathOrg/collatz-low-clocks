import Collatz.Community.Ledger.SparseLinearPurchase

/-! Guard-free Small splices for the sparse gate families.
In `SparseMixedPurchase`, `SparseBalancedPurchase` and `SparseLinearPurchase` the `2^77` phase guard
is used only to obtain `Small B` and `Small c` (`SparseMixedPhase.both` and its analogues). Here
those two Small facts are the inputs, so every gate member with a Small lower arm at any time pays,
whatever the binary phase of its tower. (`SparseGate881Blocks.Lane` is already guard-free.) -/
namespace CollatzConjecture.GuardFreeSmallSplice
open Function SparseReverseBlocks
open TriplingSparseObstruction (oorWitness)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
open OneFamilyChainEndToEnd (V label_iterate)
open TriplingMersenneSupport (S paperRequests)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)
open Row314ReverseTernary (PairSmall)
open SparseReverseClock (Mixed)
set_option maxHeartbeats 1000000

/-- Cash in the sparse interval below a sparse `B` at its own rank. -/
private theorem cash_at {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (sb : S b) (below : TriplingAgreementBelowWith V P b) :
    ∀ x, 0<x → 196609*x ≤ b → (P x ↔ P 1) := fun x xp c => by
  have y : V b = b := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) sb
  exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp (c.trans_eq y.symm)

/-- The splice from two Small arms, a cheaper gate `c` and a bridge into `9b-1`. -/
private theorem splice {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b c t : ℕ}
    (cash : ∀ x, 0<x → 196609*x ≤ b → (P x ↔ P 1)) (less : c < b)
    (lo : Small b) (aux : Small c) (gate : Q P c)
    (hit : shortcutStep^[t] (9*c-1) = 9*b-1) : Q P b := by
  obtain ⟨i,ip,ic⟩ := lo
  obtain ⟨j,jp,jc⟩ := aux
  have left := (label_iterate inv i b).trans (cash _ ip ic)
  have right := (label_iterate inv j c).trans (cash _ jp (jc.trans less.le))
  have arm := label_iterate inv t (9*c-1)
  rw [hit] at arm
  exact left.trans (right.symm.trans (gate.trans arm))

/-- Mixed (clock 81) gate, no phase guard. -/
theorem mixed_paid {l q w v : ℕ} (h : SparseMixedGate.Link l q w v)
    (mem : oorWitness (SparseMixedGate.B l)) (lo : Small (SparseMixedGate.B l))
    (aux : Small (buyer v)) : Paid (SparseMixedGate.B l) := by
  intro P inv below
  obtain ⟨a,_,lt⟩ := SparseMixedPurchase.guard h mem
  exact splice inv (cash_at inv a below) h.less lo aux
    (below _ (by unfold buyer;omega) (by unfold buyer;omega) lt) h.bridge

/-- Balanced gate, no phase guard. -/
theorem balanced_paid {k p q w v : ℕ} (h : SparseBalancedGate.Link k p q w v)
    (mem : oorWitness (buyer k)) (lo : Small (buyer k)) (aux : Small (buyer v)) :
    Paid (buyer k) := by
  intro P inv below
  obtain ⟨a,_,lt⟩ := SparseBalancedPurchase.guard h mem
  exact splice inv (cash_at inv a below) (show buyer v<buyer k by have := h.ratio.2;omega) lo aux
    (below _ (by unfold buyer;omega) (by unfold buyer;omega) lt) h.bridge

/-- Linear gate, no phase guard. -/
theorem linear_paid {k d q z w v : ℕ} (h : SparseLinearGate.Link k d q z w v)
    (mem : oorWitness (buyer k)) (lo : Small (buyer k)) (aux : Small (buyer v)) :
    Paid (buyer k) := by
  intro P inv below
  obtain ⟨a,_,lt⟩ := SparseLinearPurchase.guard h mem
  exact splice inv (cash_at inv a below) (show buyer v<buyer k by have := h.ratio.2;omega) lo aux
    (below _ (by unfold buyer;omega) (by unfold buyer;omega) lt) h.bridge

/-! Guard-free lanes: the phase guard replaced by the two Small facts. -/

def MixedLane (b : ℕ) := ∃ l q w v, b=SparseMixedGate.B l ∧ SparseMixedGate.Link l q w v ∧
  oorWitness b ∧ Small b ∧ Small (buyer v)
def BalancedLane (b : ℕ) := ∃ k p q w v, b=buyer k ∧ SparseBalancedGate.Link k p q w v ∧
  oorWitness b ∧ Small b ∧ Small (buyer v)
def LinearLane (b : ℕ) := ∃ k d q z w v, b=buyer k ∧ SparseLinearGate.Link k d q z w v ∧
  oorWitness b ∧ Small b ∧ Small (buyer v)

theorem mixed_lane {b : ℕ} (h : MixedLane b) : Paid b := by
  obtain ⟨l,q,w,v,rfl,lk,y,s1,s2⟩ := h
  exact mixed_paid lk y s1 s2
theorem balanced_lane {b : ℕ} (h : BalancedLane b) : Paid b := by
  obtain ⟨k,p,q,w,v,rfl,lk,y,s1,s2⟩ := h
  exact balanced_paid lk y s1 s2
theorem linear_lane {b : ℕ} (h : LinearLane b) : Paid b := by
  obtain ⟨k,d,q,z,w,v,rfl,lk,y,s1,s2⟩ := h
  exact linear_paid lk y s1 s2

/-- Each phase-guarded lane is a guard-free lane. -/
theorem mixed_of_guarded {b : ℕ} (h : SparseMixedPurchase.Lane b) : MixedLane b := by
  obtain ⟨l,q,w,v,rfl,lk,y,g⟩ := h
  exact ⟨l,q,w,v,rfl,lk,y,(SparseMixedPhase.both lk g).1,(SparseMixedPhase.both lk g).2⟩
theorem balanced_of_guarded {b : ℕ} (h : SparseBalancedPurchase.Lane b) : BalancedLane b := by
  obtain ⟨k,p,q,w,v,rfl,lk,y,g⟩ := h
  exact ⟨k,p,q,w,v,rfl,lk,y,(SparseBalancedPurchase.both lk g).1,(SparseBalancedPurchase.both lk g).2⟩
theorem linear_of_guarded {b : ℕ} (h : SparseLinearPurchase.Lane b) : LinearLane b := by
  obtain ⟨k,d,q,z,w,v,rfl,lk,y,g⟩ := h
  exact ⟨k,d,q,z,w,v,rfl,lk,y,(SparseLinearPurchase.both lk g).1,(SparseLinearPurchase.both lk g).2⟩

/-- The sparse remainder with every guard-free gate lane removed. -/
def Remaining : Prop := ∀ b,0<b → S b → ¬PairSmall 196609 b → ¬Mixed b →
  ¬SparseGate881Blocks.Lane b → ¬MixedLane b → ¬BalancedLane b → ¬LinearLane b → Paid b

theorem collatz_iff : (∀ n, 0<n → ReachesOne n) ↔ Remaining := by
  rw [SparseLinearPurchase.collatz_iff]
  constructor
  · exact fun f b p s a c e m h li => f b p s a c e (fun x => m (mixed_of_guarded x))
      (fun x => h (balanced_of_guarded x)) (fun x => li (linear_of_guarded x))
  intro f b p s a c e m h li
  by_cases m' : MixedLane b
  · exact mixed_lane m'
  by_cases h' : BalancedLane b
  · exact balanced_lane h'
  by_cases li' : LinearLane b
  · exact linear_lane li'
  exact f b p s a c e m' h' li'

#print axioms mixed_paid
#print axioms balanced_paid
#print axioms linear_paid
#print axioms collatz_iff
end CollatzConjecture.GuardFreeSmallSplice
