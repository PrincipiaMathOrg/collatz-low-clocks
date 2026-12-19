import Collatz.Ledger.PowerSixPair
import Collatz.Ledger.PowerNineGather

/-!
# Both orders at each actual buyer

For any prescribed clock budget use either comparison on each pair.
The earlier comparisons from both orders and the outer price are
all for the same label. The common-component specialization chooses
its buyer separately for that particular component.
-/
namespace CollatzConjecture.PowerSixBoth
open PowerSixGraph (Funds)
open PowerSixPair (Pair forced)
open PowerSixTariff (price)
open PowerSixShort (turn)
open Row314UnitCore (First minimum)
open PowerNineGather (Minimum outside Gathered)
open LinkReachWall (Meets meets_trans meets_symm)
open PowerPairTransfer (Inv)
open PowerThirtySecondRank (Demand rank)
open PowerHeightSlice (buyer)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Valid)
open Row314CommonSparse (Needed cost)
open Row314CriticalOriginal (L)
open OneFamilyChainEndToEnd (V S_mod_nine)
open TriplingMersenneSupport (S)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 65000
set_option maxHeartbeats 92000000
set_option exponentiation.threshold 8192

variable {m n u c B M b k : ℕ} {P : ℕ → Prop}

variable {H : ℕ → ℕ} {h : ℕ}

def Solve (H : ℕ → ℕ) (P : ℕ → Prop) (b k M : ℕ) :=
  ∀ v u, price u≤M → Pair P b k H v u → P (6*v+1) ∨ P (6*u+1)

theorem three (inv : Inv P) (one : P 1) (bad : ¬Q P (buyer n)) :
    ∃ m ≤ 5389+13122*n, First P m ∧ (¬P (899+2187*n) → m≤599+1458*n) := by
  have a:=turn inv (x:=599+1458*n) (y:=899+2187*n) (by omega) (by omega)
  have b:=turn inv (x:=5389+13122*n) (y:=8084+19683*n) (by omega) (by omega)
  by_cases y : P (899+2187*n)
  · have q : ¬(P (5389+13122*n) ↔ P 1) :=
      fun w => bad ((PowerThirtySecondRank.normalize inv n).mpr
        (iff_of_true y (b.mp (w.mpr one))))
    obtain ⟨m,l,h⟩:=minimum (by omega) (by omega) q
    exact ⟨m,l,h,fun z => (z y).elim⟩
  have q : ¬(P (599+1458*n) ↔ P 1) := fun w => y (a.mp (w.mpr one))
  obtain ⟨m,l,h⟩:=minimum (by omega) (by omega) q
  exact ⟨m,by omega,h,fun _ => l⟩

theorem sparse (inv : Inv P) (one : P 1) (a : Valid B) (bad : ¬Q P B) :
    ∃ m ≤ 6*B-1, First P m := by
  obtain ⟨p,r⟩:=a
  by_cases y : P B
  · have b:=turn inv (x:=6*B-1) (y:=9*B-1) (by omega) (by omega)
    exact minimum (by omega) (by omega)
      (fun w => bad (iff_of_true y (b.mp (w.mpr one))))
  obtain ⟨m,l,h⟩:=minimum p (by omega) (show ¬(P B ↔ P 1) from fun w => y (w.mpr one))
  exact ⟨m,by omega,h⟩

theorem three_funds (inv : Inv P) (one : P 1) (d : Demand (buyer n))
    (l : Below rank P (buyer n)) : Funds P (buyer n) (2^4700) :=
  fun _ p a => PowerNineComponent.bound inv one p a d l

theorem common_funds (inv : Inv P) (one : P 1) (l : Below cost P B) :
    Funds P (cost B) (1917*(L*1729)) := by
  intro x p a
  by_contra! z
  rw [Nat.mul_assoc,Nat.mul_assoc] at z
  exact a ((Row314CommonSparse.interval inv l p z).mpr one)

theorem one_funds (inv : Inv P) (one : P 1) (r : S B)
    (l : TriplingAgreementBelowWith V P B) : Funds P B 196609 := by
  intro x p a
  by_contra! z
  have cash : 196609*x ≤ V B := by
    have e : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse r
    rwa [e]
  exact a ((TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv l p cash).mpr one)

theorem below (inv : Inv P) (one : P 1) (d : Demand (buyer n))
    (l : Below rank P (buyer n)) (bad : ¬Q P (buyer n)) (H : ℕ → ℕ) :
    ∃ v u, Pair P (buyer n) (2^4700) H v u ∧ ¬P (6*v+1) ∧ ¬P (6*u+1) ∧
      512*u < 81*buyer n ∧ (¬P (899+2187*n) → 512*u < 9*buyer n) := by
  obtain ⟨m,t,f,g⟩:=three inv one bad
  obtain ⟨v,u,e,a,x,y⟩:=forced inv one (three_funds inv one d l) f H
  have p:=PowerSixTariff.floor u
  refine ⟨v,u,a,x,y,?_,?_⟩
  · unfold buyer
    omega
  intro w
  have:=g w
  unfold buyer
  omega

theorem component (a : Minimum m) (H : ℕ → ℕ) :
    ∃ n t s v u, Gathered m n t s ∧ Pair (outside m) (buyer n) (2^4700) H v u ∧
      512*u < 81*buyer n ∧ Meets m (6*v+1) ∧ Meets m (6*u+1) ∧
      Meets (6*v+1) (6*u+1) := by
  obtain ⟨n,t,s,g⟩:=PowerNineGather.gather a
  have inv : Inv (outside m) := PowerBoundaryBasin.invert (TriplingRankWall.meets_invariant m)
  obtain ⟨v,u,j,p,q,r,_⟩:=below inv (PowerNineGather.inside a).1 g.demand g.low g.split H
  have y : Meets m (6*v+1) := not_not.mp p
  have z : Meets m (6*u+1) := not_not.mp q
  exact ⟨n,t,s,v,u,g,j,r,y,z,meets_trans (meets_symm y) z⟩

theorem unmet (inv : Inv P) (one : P 1) (w : Funds P b k)
    (f : First P m) (t : m ≤ M) : ¬Solve H P b k M := by
  obtain ⟨v,u,e,j,y,z⟩:=forced inv one w f H
  intro r
  exact (r _ _ (e.le.trans t) j).elim y z

theorem ready (h : NoNontrivialCycle ∧ NoDivergentOrbit) :
    Solve H ReachesOne b k M :=
  fun _ _ _ _ => .inl (collatz_of_open_steps h.1 h.2 _ (by omega))

theorem three_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n, Demand (buyer n) → Below rank ReachesOne (buyer n) →
      Solve H ReachesOne (buyer n) (2^4700) (5389+13122*n) := by
  refine ⟨fun h _ _ _ => ready h,?_⟩
  intro h
  apply PowerThirtySecondRank.open_steps_iff.mpr
  intro B d l
  have u:=PowerThirtySecondRank.residue (PowerThirtySecondRank.exact_demand.mpr d)
  obtain ⟨n,rfl⟩ : ∃ n, B=buyer n := ⟨B/18432,by unfold buyer;omega⟩
  by_contra z
  obtain ⟨m,t,f,_⟩:=three invariant ⟨0,rfl⟩ z
  exact unmet invariant ⟨0,rfl⟩ (three_funds invariant ⟨0,rfl⟩ d l) f t (h n d l)

theorem common_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ B, Valid B → Needed B → Below cost ReachesOne B →
      Solve H ReachesOne (cost B) (1917*(L*1729)) (6*B-1) := by
  refine ⟨fun h _ _ _ _ => ready h,?_⟩
  intro h
  apply Row314CommonSparse.open_steps_iff.mpr
  intro B v d l
  by_contra z
  obtain ⟨m,t,f⟩:=sparse invariant ⟨0,rfl⟩ v z
  exact unmet invariant ⟨0,rfl⟩ (common_funds invariant ⟨0,rfl⟩ l) f t (h B v d l)

theorem one_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ B, 0 < B → S B → TriplingAgreementBelowWith V ReachesOne B →
      Solve H ReachesOne B 196609 (6*B-1) := by
  refine ⟨fun h _ _ _ _ => ready h,?_⟩
  intro h
  apply open_steps_of_collatz
  apply OneFamilyPaperSourceRule.reachesOne_of_S
  intro B p s
  apply OneFamilyPaperSourceRule.agreement_of_S invariant _ p (S_mod_nine s)
  intro b v q l
  by_contra z
  obtain ⟨m,t,f⟩:=sparse invariant ⟨0,rfl⟩ ⟨v,S_mod_nine q⟩ z
  exact unmet invariant ⟨0,rfl⟩ (one_funds invariant ⟨0,rfl⟩ q l) f t (h b v q l)

#print axioms three
#print axioms sparse
#print axioms three_funds
#print axioms common_funds
#print axioms one_funds
#print axioms below
#print axioms component
#print axioms unmet
#print axioms ready
#print axioms three_iff
#print axioms common_iff
#print axioms one_iff
end CollatzConjecture.PowerSixBoth
