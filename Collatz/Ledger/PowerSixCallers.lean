import Collatz.Ledger.PowerSixAddress

/-!
# Four simultaneous outer orders for one label

Minimize separately on exactly the same set of failed valid calls.
A comparison cheaper in any order can be used for this label. No
ordering inequality is carried from one rank to another.
-/
namespace CollatzConjecture.PowerSixCallers
open PowerPairTransfer (Inv)
open PowerThirtySecondRank (Demand rank)
open PowerHeightSlice (buyer)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Valid Active)
open Row314CommonSparse (Needed cost)
open Row314MixedRank (W Fast)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S paperRequests)
open ThreeLowPairRank (Q)
open Row314UnitCore (First)
open PowerSixGraph (Funds)
open PowerSixTariff (price)
open PowerSixAddress (gate)
open PowerBoundaryQuartet (halves)
set_option maxRecDepth 85000
set_option maxHeartbeats 130000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R : ℕ → ℕ} {n a c s d x b m u : ℕ}

structure Context (P : ℕ → Prop) (n c s d : ℕ) : Prop where
  demand : Demand (buyer n)
  three : Below rank P (buyer n)
  valid : Valid c
  needed : Needed c
  common : Below cost P c
  paper : S s
  single : Below V P s
  mixed : Row314MixedRank.S d
  slow : ¬Fast d
  blend : Below W P d

def Miss (P : ℕ → Prop) (n c s d : ℕ) :=
  ¬Q P (buyer n) ∧ ¬Q P c ∧ ¬Q P s ∧ ¬Q P d

def Bar (n c s d b : ℕ) :=
  rank (buyer n) ≤ rank b ∧ cost c ≤ cost b ∧ s ≤ V b ∧ d ≤ W b

theorem select (R : ℕ → ℕ) (v : Valid a) (z : ¬Q P a) :
    ∃ b, Valid b ∧ Below R P b ∧ ¬Q P b := by
  classical
  have e : ∃ t, ∃ b, Valid b ∧ R b=t ∧ ¬Q P b := ⟨_,a,v,rfl,z⟩
  obtain ⟨b,r,q,y⟩:=Nat.find_spec e
  refine ⟨b,r,?_,y⟩
  intro j p o h
  by_contra f
  exact Nat.find_min e (h.trans_eq q) ⟨j,⟨p,o⟩,rfl,f⟩

theorem paper_active (a : Active V b) : S b := by
  obtain ⟨⟨p,_⟩,P,inv,l,z⟩:=a
  cases e : TriplingOneFamilySparseRequests.sparse Nat.size paperRequests b with
  | true => exact e
  | false =>
    exact (z (TriplingOneFamilySparseRequests.outside
      OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv p e l)).elim

theorem paper_profile (h : S b) : b%144=10 :=
  TriplingOneFamilySparseRequests.sparse_profile h

theorem paper_price (h : S b) : V b=b :=
  TriplingOneFamilySparseRequests.rank_at_sparse h

theorem common_profile (h : Needed b) : b%72=10 := by
  rcases h with ⟨⟨j,_,_,_,rfl,_⟩,_⟩|⟨s,_⟩
  · unfold Row314CommonRank.parent
    omega
  have r:=Row314MixedRank.profile s
  omega

theorem together (inv : Inv P) (q : Demand (buyer n)) (l : Below rank P (buyer n))
    (z : ¬Q P (buyer n)) : ∃ c s d, Context P n c s d ∧ Miss P n c s d := by
  have v : Valid (buyer n) := ⟨by unfold buyer;omega,by unfold buyer;omega⟩
  obtain ⟨c,r,i,f⟩:=select cost v z
  obtain ⟨s,e,j,g⟩:=select V v z
  obtain ⟨d,t,k,h⟩:=select W v z
  obtain ⟨o,_,y⟩:=Row314MixedRank.active (c:=d) ⟨t,P,inv,k,h⟩
  exact ⟨c,s,d,⟨q,l,r,Row314CommonSparse.needed ⟨r,P,inv,i,f⟩,i,
    paper_active ⟨e,P,inv,j,g⟩,j,o,y,k⟩,z,f,g,h⟩

theorem pick (inv : Inv P) (one : P 1) (p : 0 < x) (z : ¬P x) :
    ∃ n c s d, Context P n c s d ∧ Miss P n c s d := by
  obtain ⟨n,q,l,g⟩:=PowerNineComponent.select inv one p z
  exact ⟨n,together inv q l g⟩

theorem stop (l : Below R P a) (v : Valid b) (z : ¬Q P b) : R a ≤ R b :=
  le_of_not_gt (fun h => z (l b v.1 v.2 h))

theorem barred (j : Context P n c s d) (v : Valid b) (z : ¬Q P b) : Bar n c s d b :=
  ⟨stop j.three v z,stop j.common v z,
    (paper_price j.paper).symm.trans_le (stop j.single v z),
    (Row314MixedRank.inside j.mixed).symm.trans_le (stop j.blend v z)⟩

theorem use_earlier (j : Context P n c s d) (v : Valid b) (r : ¬Bar n c s d b) : Q P b := by
  by_contra e
  exact r (barred j v e)

theorem mixed_funds (inv : Inv P) (one : P 1) (j : Context P n c s d) :
    Funds P d 1729 := by
  intro x p a
  by_contra! z
  exact a ((Row314MixedRank.interval inv j.blend p
    (z.trans_eq (Row314MixedRank.inside j.mixed).symm)).mpr one)

theorem cap (inv : Inv P) (one : P 1) (r : b%72=10) (z : ¬Q P b)
    (f : First P m) : m ≤ 6*b-1 ∧ (¬P b → 2*m ≤ b) := by
  have v : Valid b := ⟨by omega,by omega⟩
  obtain ⟨y,h,w⟩:=PowerSixBoth.sparse inv one v z
  refine ⟨?_,?_⟩
  · by_contra! g
    exact w.differs (f.prior _ (by have:=w.large;omega) w.unit (by omega))
  intro e
  by_contra! g
  have p:=f.prior (b/2) (by omega) (by omega) (by omega)
  have a:=halves inv (b/2)
  rw [show 2*(b/2)=b by omega] at a
  exact e (a.mpr (p.mpr one))

theorem tag (inv : Inv P) (j : Context P n c s d) (f : First P (price u))
    (r : u%96=13) : Bar n c s d (gate u) := by
  obtain ⟨g,e⟩:=PowerSixAddress.inverse r
  have p:=(PowerSixAddress.tagged r).1
  have a:=PowerSixPair.start inv f p
  apply barred j ⟨by omega,by omega⟩
  intro h
  have l:=(PowerSixAddress.exact_call inv g).mp h
  rw [e] at l
  exact f.differs ((PowerSixTariff.label inv u).trans (l.symm.trans a))

#print axioms select
#print axioms paper_active
#print axioms paper_profile
#print axioms paper_price
#print axioms common_profile
#print axioms together
#print axioms pick
#print axioms stop
#print axioms barred
#print axioms use_earlier
#print axioms mixed_funds
#print axioms cap
#print axioms tag
end CollatzConjecture.PowerSixCallers
