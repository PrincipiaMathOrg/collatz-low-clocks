import Collatz.Community.Ledger.SparseMixedPhase
import Collatz.Community.Ledger.SparseMixedCRT
import Collatz.Community.Ledger.SparseGate881Blocks
namespace CollatzConjecture.SparseMixedPurchase
open Function SparseReverseBlocks SparseMixedGate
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
variable {l q w v : ℕ}

theorem guard (h : Link l q w v) (mem : oorWitness (B l)) :
    S (B l) ∧ S (buyer v) ∧ V (buyer v)<V (B l) := by
  have a:=support mem
  have b:=support (h.keep mem)
  have x : V (buyer v)=buyer v := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) b
  have y : V (B l)=B l := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) a
  exact ⟨a,b,by rw [x,y];exact h.less⟩

theorem splice {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (h : Link l q w v) (phase : 2^77∣tower (81*l)) (gate : Q P (buyer v))
    (cash : ∀ x, 0<x → 196609*x≤B l → (P x ↔ P 1)) : Q P (B l) := by
  obtain ⟨⟨i,ip,ic⟩,⟨j,jp,jc⟩⟩:=SparseMixedPhase.both h phase
  have left:=(label_iterate inv i (B l)).trans (cash _ ip ic)
  have right:=(label_iterate inv j (buyer v)).trans (cash _ jp (jc.trans h.less.le))
  have arm:=label_iterate inv (q+16) (9*buyer v-1)
  rw [h.bridge] at arm
  exact left.trans (right.symm.trans (gate.trans arm))

theorem step {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (h : Link l q w v) (phase : 2^77∣tower (81*l)) : Step P (81*l) := by
  intro early small
  have lt:=h.less
  unfold B buyer at lt
  exact splice inv h phase (early v (by omega)) small

theorem paid (h : Link l q w v) (mem : oorWitness (B l))
    (phase : 2^77∣tower (81*l)) : Paid (B l) := by
  intro P inv below
  obtain ⟨a,_,lt⟩:=guard h mem
  have y : V (B l)=B l := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) a
  refine splice inv h phase (below _ (by unfold buyer;omega) (by unfold buyer;omega) lt) ?_
  intro x xp cash
  exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp (cash.trans_eq y.symm)

def Success (l q : ℕ) := ∃ w v, Link l q w v ∧ oorWitness (B l) ∧ oorWitness (buyer v) ∧
  S (B l) ∧ S (buyer v) ∧ V (buyer v)<V (B l) ∧ Paid (B l)

theorem success {N : ℕ} (h : Link l q w v) (f : Fits N (81*l)) : Success l q := by
  have m : oorWitness (B l) :=
    (blocked (Nat.zero_le N) (by rw [pow_zero];exact one_dvd _) f).1
  obtain ⟨a,b,r⟩:=guard h m
  have ph : 2^77∣tower (81*l) :=
    dvd_trans (show 2^77∣width N from pow_dvd_pow 2 (by omega)) f.1
  exact ⟨w,v,h,m,h.keep m,a,b,r,paid h m ph⟩

theorem first {N i : ℕ} (f : Fits N (347409+531441*i)) :
    Success (4289+6561*i) 3 := by
  apply success (N:=N) (SparseMixedCRT.first i)
  rwa [show 81*(4289+6561*i)=347409+531441*i by omega]

theorem blocks (q N : ℕ) (d : 3≤q) (big : q+9≤N) :
    ∃ r a, r<3^(q+5) ∧ ∀ i<3^(N-(q+9)),
      let l:=r+3^(q+5)*(a+width N*i)
      Fits N (81*l) ∧ Success l q := by
  obtain ⟨r,small,links⟩:=SparseMixedCRT.address q d
  have scale : 3^(q+9)=81*3^(q+5) := by rw [show q+9=4+(q+5) by omega,pow_add];rfl
  have bound : 81*r<3^(q+9) := by rw [scale];omega
  obtain ⟨a,f⟩:=impose bound big
  refine ⟨r,a,small,?_⟩
  intro i sm
  have fit:=f i sm
  rw [scale,mul_assoc,←mul_add] at fit
  obtain ⟨w,v,h⟩:=links (a+width N*i)
  exact ⟨fit,success h fit⟩

def Lane (b : ℕ) := ∃ l q w v, b=B l ∧ Link l q w v ∧ oorWitness b ∧ 2^77∣tower (81*l)

def Remaining : Prop := ∀ b,0<b → S b → ¬PairSmall 196609 b → ¬Mixed b →
  ¬SparseGate881Blocks.Lane b → ¬Lane b → Paid b

theorem collatz_iff : (∀ n, 0<n → ReachesOne n) ↔ Remaining := by
  rw [SparseGate881Blocks.collatz_iff]
  constructor
  · exact fun f b p s a c e _ => f b p s a c e
  intro f b p s a c e
  by_cases cut : Lane b
  · obtain ⟨l,q,w,v,rfl,h,m,z⟩:=cut
    exact paid h m z
  exact f b p s a c e cut

#print axioms step
#print axioms paid
#print axioms first
#print axioms blocks
#print axioms collatz_iff
end CollatzConjecture.SparseMixedPurchase
