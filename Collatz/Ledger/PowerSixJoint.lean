import Collatz.Ledger.PowerSixCallers
import Collatz.Ledger.PowerSixExit

/-!
# A single pair with all four outer orders available

The bar on a valid comparison consists of four independent weak
inequalities. A single strict improvement pays the comparison. At
a tagged price, membership in a sparse support identifies its buyer.
-/
namespace CollatzConjecture.PowerSixJoint
open PowerPairTransfer (Inv)
open PowerSixCallers (Context Miss Bar barred paper_profile paper_price common_profile cap)
open PowerSixBoth (three_funds common_funds one_funds)
open PowerSixPair (Pair)
open PowerSixTariff (price positive label)
open PowerSixExit (Kept keep)
open PowerSixAddress (gate)
open PowerSixGraph (Funds)
open PowerHeightSlice (buyer)
open Row314CriticalTransfer (Valid)
open Row314CommonSparse (cost)
open Row314CriticalOriginal (L)
open Row314MixedRank (W)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open Row314UnitCore (First)
open ThreeLowPairRank (Q)
open PowerNineGather (Minimum outside Gathered)
open LinkReachWall (Meets meets_symm meets_trans)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 86000
set_option maxHeartbeats 129000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {H : ℕ → ℕ} {n c s d m x v u b k : ℕ}

def Tag (n c s d u : ℕ) :=
  u%96=13 → u%192=13 ∧ gate u%144=10 ∧ Bar n c s d (gate u) ∧
    (S (gate u) → gate u=s) ∧ (Row314MixedRank.S (gate u) → gate u=d)

def Cap (P : ℕ → Prop) (u b : ℕ) :=
  price u ≤ 6*b-1 ∧ (¬P b → 2*price u ≤ b)

def Address (n c s d m : ℕ) :=
  ∃ x, x%8=5 ∧ (m=2*gate x-1 ∨ m=6*gate x-1) ∧
    (Valid (gate x) → Bar n c s d (gate x))

structure Joint (P : ℕ → Prop) (H : ℕ → ℕ) (n c s d v u : ℕ) : Prop where
  context : Context P n c s d
  pair : Pair P (buyer n) (2^4700) H v u
  kept : Kept v u
  tagged : Tag n c s d u
  home : Address n c s d (price u)
  upper : price u ≤ 5389+13122*n
  lower : ¬P (899+2187*n) → price u ≤ 599+1458*n
  bound : 512*u < 81*buyer n
  short : ¬P (899+2187*n) → 512*u < 9*buyer n
  common : Cap P u c
  single : Cap P u s
  mixed : Cap P u d
  commonBase : cost c < 1917*(L*1729)*price u
  singleBase : s < 196609*price u
  mixedBase : d < 1729*price u

theorem tagged (inv : Inv P) (j : Context P n c s d) (q : Kept v u)
    (f : First P (price u)) (a : Cap P u s) (e : Cap P u d) : Tag n c s d u := by
  intro r
  have z:=(q.2 (by omega)).1.1
  have g:=PowerSixCallers.tag inv j f r
  have y:=(PowerSixAddress.tagged r).2.1
  have w : gate u%144=10 := by unfold gate;omega
  refine ⟨by omega,w,g,?_,?_⟩
  · intro h
    have u:=g.2.2.1
    rw [paper_price h] at u
    have t:=a.1
    omega
  intro h
  have b:=g.2.2.2
  rw [Row314MixedRank.inside h] at b
  have t:=e.1
  omega

theorem address (inv : Inv P) (j : Context P n c s d) (f : First P m) :
    Address n c s d m := by
  obtain ⟨x,o,_,e,_,_,_,z⟩:=PowerSixAddress.first inv f
  exact ⟨x,o,e,fun w => barred j w z⟩

theorem joint (inv : Inv P) (one : P 1) (j : Context P n c s d)
    (r : Miss P n c s d) (H : ℕ → ℕ) :
    ∃ v u, Joint P H n c s d v u ∧ ¬P (6*v+1) ∧ ¬P (6*u+1) := by
  obtain ⟨m,t,f,g⟩:=PowerSixBoth.three inv one r.1
  obtain ⟨v,u,h,l,y,z⟩:=PowerSixPair.forced inv one
    (three_funds inv one j.demand j.three) f H
  subst m
  have q:=keep inv one l y z
  have sc:=common_profile j.needed
  have ps:=paper_profile j.paper
  have pd:=Row314MixedRank.profile j.mixed
  have a : Cap P u s:=cap inv one (by omega) r.2.2.1 f
  have e : Cap P u d:=cap inv one (by omega) r.2.2.2 f
  have m : ¬P (price u) := fun h => z ((label inv u).mp h)
  refine ⟨v,u,⟨j,l,q,tagged inv j q f a e,address inv j f,t,g,?_,?_,
    cap inv one sc r.2.1 f,a,e,
    common_funds inv one j.common _ (positive _) m,
    one_funds inv one j.paper j.single _ (positive _) m,
    PowerSixCallers.mixed_funds inv one j _ (positive _) m⟩,y,z⟩
  · have x:=PowerSixTariff.floor u
    unfold buyer
    omega
  intro w
  have h:=g w
  have x:=PowerSixTariff.floor u
  unfold buyer
  omega

theorem forced (inv : Inv P) (one : P 1) (p : 0 < x) (z : ¬P x) (H : ℕ → ℕ) :
    ∃ n c s d v u, Joint P H n c s d v u ∧ ¬P (6*v+1) ∧ ¬P (6*u+1) := by
  obtain ⟨n,c,s,d,j,r⟩:=PowerSixCallers.pick inv one p z
  exact ⟨n,c,s,d,joint inv one j r H⟩

theorem component (a : Minimum m) (H : ℕ → ℕ) :
    ∃ n c s d i j v u, Gathered m n i j ∧ Joint (outside m) H n c s d v u ∧
      Meets m (6*v+1) ∧ Meets m (6*u+1) ∧ Meets (6*v+1) (6*u+1) := by
  obtain ⟨n,i,j,g⟩:=PowerNineGather.gather a
  have inv : Inv (outside m) := PowerBoundaryBasin.invert (TriplingRankWall.meets_invariant m)
  obtain ⟨c,s,d,t,h⟩:=PowerSixCallers.together inv g.demand g.low g.split
  obtain ⟨v,u,q,y,z⟩:=joint inv (PowerNineGather.inside a).1 t h H
  have p : Meets m (6*v+1) := not_not.mp y
  have r : Meets m (6*u+1) := not_not.mp z
  exact ⟨n,c,s,d,i,j,v,u,g,q,p,r,meets_trans (meets_symm p) r⟩

def Solve (P : ℕ → Prop) (H : ℕ → ℕ) :=
  ∀ n c s d v u, Joint P H n c s d v u → P (6*v+1) ∨ P (6*u+1)

theorem open_steps_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Solve ReachesOne H := by
  refine ⟨fun a _ _ _ _ _ _ _ => .inl (collatz_of_open_steps a.1 a.2 _ (by omega)),?_⟩
  intro h
  apply open_steps_of_collatz
  intro x p
  by_contra z
  obtain ⟨n,c,s,d,v,u,j,l,r⟩:=forced invariant ⟨0,rfl⟩ p z H
  exact (h n c s d v u j).elim l r

#print axioms tagged
#print axioms address
#print axioms joint
#print axioms forced
#print axioms component
#print axioms open_steps_iff
end CollatzConjecture.PowerSixJoint
