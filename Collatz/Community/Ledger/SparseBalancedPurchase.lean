import Collatz.Community.Ledger.SparseMixedPhase
import Collatz.Community.Ledger.SparseBalancedAddress
import Collatz.Community.Ledger.SparseMixedPurchase
namespace CollatzConjecture.SparseBalancedPurchase
open Function SparseReverseBlocks SparseBalancedGate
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
variable {k p q w v : ℕ}

theorem both (h : Link k p q w v) (phase : 2^77∣tower k) :
    Small (buyer k) ∧ Small (buyer v) := by
  refine ⟨SparseMixedPhase.deep phase,SparseMixedPhase.deep ?_⟩
  rw [←h.bin]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ h.high) _

theorem guard (h : Link k p q w v) (mem : oorWitness (buyer k)) :
    S (buyer k) ∧ S (buyer v) ∧ V (buyer v)<V (buyer k) := by
  have a:=support mem
  have b:=support (h.preserve mem)
  have x : V (buyer v)=buyer v := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) b
  have y : V (buyer k)=buyer k := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) a
  exact ⟨a,b,by rw [x,y];exact (show buyer v<buyer k by have := h.ratio.2;omega)⟩

theorem splice {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (h : Link k p q w v) (phase : 2^77∣tower k) (gate : Q P (buyer v))
    (cash : ∀ x, 0<x → 196609*x≤buyer k → (P x ↔ P 1)) : Q P (buyer k) := by
  obtain ⟨⟨i,ip,ic⟩,⟨j,jp,jc⟩⟩:=both h phase
  have left:=(label_iterate inv i (buyer k)).trans (cash _ ip ic)
  have right:=(label_iterate inv j (buyer v)).trans (cash _ jp (jc.trans (show buyer v<buyer k by have := h.ratio.2;omega).le))
  have arm:=label_iterate inv (p+(q+4)) (9*buyer v-1)
  rw [h.bridge] at arm
  exact left.trans (right.symm.trans (gate.trans arm))

theorem step {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (h : Link k p q w v) (phase : 2^77∣tower k) : Step P k := by
  intro early small
  have lt:=(show buyer v<buyer k by have := h.ratio.2;omega)
  unfold buyer at lt
  exact splice inv h phase (early v (by omega)) small

theorem paid (h : Link k p q w v) (mem : oorWitness (buyer k))
    (phase : 2^77∣tower k) : Paid (buyer k) := by
  intro P inv below
  obtain ⟨a,_,lt⟩:=guard h mem
  have y : V (buyer k)=buyer k := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) a
  refine splice inv h phase (below _ (by unfold buyer;omega) (by unfold buyer;omega) lt) ?_
  intro x xp cash
  exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp (cash.trans_eq y.symm)


theorem exact_depth (h : Link k p q w v) : ¬3^(q+3) ∣ 2^p*X k+1 := by
  have a : ¬3∣w := by
    intro e
    have r : 3∣2^q*w := dvd_mul_of_dvd_right e _
    rw [h.bin] at r; unfold tower at r;omega
  rw [show q+3=q+2+1 by omega,pow_succ,←h.tern]
  exact fun dv => a (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<3^(q+2)) dv)

theorem same_clock_off (h : Link k p q w v) (cap : q≤2*p) :
    ¬3^(SparseReverseClock.depth p) ∣ 2^p*X k+1 := by
  intro dv
  exact exact_depth h ((pow_dvd_pow 3 (by unfold SparseReverseClock.depth;omega)).trans dv)

def Success (k p q : ℕ) := ∃ w v, Link k p q w v ∧ oorWitness (buyer k) ∧ oorWitness (buyer v) ∧
  S (buyer k) ∧ S (buyer v) ∧ V (buyer v)<V (buyer k) ∧ Paid (buyer k)

theorem success {N : ℕ} (h : Link k p q w v) (f : Fits N k) : Success k p q := by
  have m : oorWitness (buyer k) :=
    (blocked (Nat.zero_le N) (by rw [pow_zero];exact one_dvd _) f).1
  obtain ⟨a,b,r⟩:=guard h m
  have ph : 2^77∣tower k :=
    dvd_trans (show 2^77∣width N from pow_dvd_pow 2 (by omega)) f.1
  exact ⟨w,v,h,m,h.preserve m,a,b,r,paid h m ph⟩

theorem blocks {a e : ℕ} (sm : a<3^e) :
    ∃ p q r, e+77≤p ∧ p<3*SparseReverseClock.orbit e ∧ p<q ∧ q≤2*p ∧
      ∀ N, q+3≤N → ∃ s, ∀ i<3^(N-(q+3)),
        let k:=r+3^(q+3)*(s+width N*i)
        k%3^e=a ∧ Fits N k ∧ Success k p q := by
  obtain ⟨p,q,r,ep,up,pq,cap,small,all⟩:=SparseBalancedAddress.refine_address sm
  refine ⟨p,q,r,ep,up,pq,cap,?_⟩
  intro N big
  obtain ⟨s,f⟩:=impose small big
  refine ⟨s,?_⟩
  intro i lt
  obtain ⟨tag,w,v,h⟩:=all (s+width N*i)
  exact ⟨tag,f i lt,success h (f i lt)⟩

def Lane (b : ℕ) := ∃ k p q w v, b=buyer k ∧ Link k p q w v ∧ oorWitness b ∧ 2^77∣tower k

def Remaining : Prop := ∀ b,0<b → S b → ¬PairSmall 196609 b → ¬Mixed b →
  ¬SparseGate881Blocks.Lane b → ¬SparseMixedPurchase.Lane b → ¬Lane b → Paid b

theorem collatz_iff : (∀ n, 0<n → ReachesOne n) ↔ Remaining := by
  rw [SparseMixedPurchase.collatz_iff]
  constructor
  · exact fun f b p s a c e m _ => f b p s a c e m
  intro f b p s a c e m
  by_cases cut : Lane b
  · obtain ⟨k,p,q,w,v,rfl,h,y,z⟩:=cut
    exact paid h y z
  exact f b p s a c e m cut

#print axioms paid
#print axioms step
#print axioms exact_depth
#print axioms blocks
#print axioms collatz_iff
end CollatzConjecture.SparseBalancedPurchase
