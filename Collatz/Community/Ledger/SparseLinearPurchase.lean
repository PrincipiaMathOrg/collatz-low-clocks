import Collatz.Community.Ledger.SparseMixedPhase
import Collatz.Community.Ledger.SparseLinearAddress
import Collatz.Community.Ledger.SparseBalancedPurchase
namespace CollatzConjecture.SparseLinearPurchase
open Function SparseReverseBlocks SparseLinearGate SparseLinearPath SparseLinearAddress
open TriplingSparseObstruction (oorWitness)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
open OneFamilyChainEndToEnd (V label_iterate)
open OneFamilyBoundedRank (Step)
open TriplingMersenneSupport (S paperRequests)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)
open SparseGate881 (support)
open SparseReverseObstruction (blocked)
open Row314ReverseTernary (PairSmall)
open SparseReverseClock (Mixed)
set_option maxRecDepth 30000
set_option maxHeartbeats 1300000
variable {k d q z w v : ℕ}

theorem both (h : Link k d q z w v) (phase : 2^77∣tower k) :
    Small (buyer k) ∧ Small (buyer v) := by
  refine ⟨SparseMixedPhase.deep phase,SparseMixedPhase.deep ?_⟩
  rw [←h.bin]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ h.timer.high) _

theorem guard (h : Link k d q z w v) (mem : oorWitness (buyer k)) :
    S (buyer k) ∧ S (buyer v) ∧ V (buyer v)<V (buyer k) := by
  have a:=support mem
  have b:=support (h.preserve mem)
  have x : V (buyer v)=buyer v := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) b
  have y : V (buyer k)=buyer k := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) a
  exact ⟨a,b,by rw [x,y];exact (show buyer v<buyer k by have := h.ratio.2;omega)⟩

theorem splice {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (h : Link k d q z w v) (phase : 2^77∣tower k) (gate : Q P (buyer v))
    (cash : ∀ x, 0<x → 196609*x≤buyer k → (P x ↔ P 1)) : Q P (buyer k) := by
  obtain ⟨⟨i,ip,ic⟩,⟨j,jp,jc⟩⟩:=both h phase
  have left:=(label_iterate inv i (buyer k)).trans (cash _ ip ic)
  have right:=(label_iterate inv j (buyer v)).trans (cash _ jp (jc.trans (show buyer v<buyer k by have := h.ratio.2;omega).le))
  have arm:=label_iterate inv (length d+(q+4)) (9*buyer v-1)
  rw [h.bridge] at arm
  exact left.trans (right.symm.trans (gate.trans arm))

theorem step {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (h : Link k d q z w v) (phase : 2^77∣tower k) : Step P k := by
  intro early small
  have lt:=(show buyer v<buyer k by have := h.ratio.2;omega)
  unfold buyer at lt
  exact splice inv h phase (early v (by omega)) small

theorem paid (h : Link k d q z w v) (mem : oorWitness (buyer k))
    (phase : 2^77∣tower k) : Paid (buyer k) := by
  intro P inv below
  obtain ⟨a,_,lt⟩:=guard h mem
  have y : V (buyer k)=buyer k := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) a
  refine splice inv h phase (below _ (by unfold buyer;omega) (by unfold buyer;omega) lt) ?_
  intro x xp cash
  exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp (cash.trans_eq y.symm)


def Lane (b : ℕ) := ∃ k d q z w v, b=buyer k ∧ Link k d q z w v ∧ oorWitness b ∧ 2^77∣tower k

def Remaining : Prop := ∀ b,0<b → S b → ¬PairSmall 196609 b → ¬Mixed b →
  ¬SparseGate881Blocks.Lane b → ¬SparseMixedPurchase.Lane b → ¬SparseBalancedPurchase.Lane b →
    ¬Lane b → Paid b

theorem collatz_iff : (∀ n, 0<n → ReachesOne n) ↔ Remaining := by
  rw [SparseBalancedPurchase.collatz_iff]
  constructor
  · exact fun f b p s a c e m h _ => f b p s a c e m h
  intro f b p s a c e m h
  by_cases cut : Lane b
  · obtain ⟨k,d,q,z,w,v,rfl,l,y,g⟩:=cut
    exact paid l y g
  exact f b p s a c e m h cut

theorem uniform (e : ℕ) :
    ∃ m n, m≤7*e+110 ∧ n≤11*e+173 ∧ ∀ a<3^e,
      ∃ A v, A<3^m ∧ ∀ j, let k:=A+3^m*j
        k%3^e=a ∧ ∀ N, Fits N k → Lane (buyer k) ∧ Paid (buyer k) ∧
          S (buyer k) ∧ S (buyer (v+2^n*j)) ∧
          V (buyer (v+2^n*j))<V (buyer k) ∧
          shortcutStep^[n] (9*buyer (v+2^n*j)-1)=9*buyer k-1 := by
  obtain ⟨q,c⟩:=SparseLinearClock.choose (e+4)
  refine ⟨_,_,(bounds c).1,(bounds c).2,?_⟩
  intro a sm
  obtain ⟨A,v,r,all⟩:=refine_address c sm
  refine ⟨A,v,r,?_⟩
  intro j
  obtain ⟨tag,z,w,h⟩:=all j
  refine ⟨tag,?_⟩
  intro N fit
  have y:=(blocked (Nat.zero_le N) (by rw [pow_zero];exact one_dvd _) fit).1
  have ph : 2^77∣tower (A+3^cost e q*j) :=
    dvd_trans (show 2^77∣width N from pow_dvd_pow 2 (by omega)) fit.1
  obtain ⟨l,r',lt⟩:=guard h y
  refine ⟨⟨_,_,_,_,_,_,rfl,h,y,ph⟩,paid h y ph,l,r',lt,?_⟩
  have t:=h.bridge
  rw [show length (e+4)+(q+4)=span e q by unfold span;omega] at t
  exact t
#print axioms step
#print axioms paid
#print axioms uniform
#print axioms collatz_iff
end CollatzConjecture.SparseLinearPurchase
