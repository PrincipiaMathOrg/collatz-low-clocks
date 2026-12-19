import Collatz.Ledger.PowerSixtyFourthFirst
import Collatz.Ledger.PowerOneTwentyEighthRank
import Collatz.Ledger.PowerGapPrice
import Collatz.Ledger.PowerActualFloor

/-!
# Common first failures at the equal-slope comparison

A single choice of v,t,u and physical home b now carries two further
orders. The first failure across all labels can move only from its
own previous buyer. If the true first buyer differs, both normalized
arms of the former fail. In particular its ordinary index cannot be
late. All four of the original calls are still required to fail.
-/
namespace CollatzConjecture.PowerOneTwentyEighthFirst
open PowerHeadJoint (Bundle)
open PowerFirstTrack (Site Step)
open PowerFirstRay (First Split Moved)
open PowerFirstCover (Half half Gap gap one)
open PowerHeightSlice (buyer)
open PowerSixTariff (price)
open PowerSixCallers (Bar Miss barred)
open PowerGapPrice (Late Pinned)
open PowerOneTwentyEighthRank (rank push Demand)
open Row314CriticalTransfer (Active Valid)
open Row314CommonRank (Below)
open PowerSixGraph (Funds)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 140000
set_option maxHeartbeats 185000000
set_option exponentiation.threshold 10000

variable {H : ℕ → ℕ} {n c s d b v t u x a i j p q : ℕ}

theorem move (f : First PowerSixtyFourthRank.rank (half i)) (h : First rank (gap p)) :
    (i=2*p ∨ (i%2=1 ∧ Moved push.plan (half i) (gap p))) ∧
      gap p < 2^88*half i := by
  rcases PowerFirstRay.successor (R:=push.plan) f h with e|w
  · exact ⟨.inl (by unfold half gap at e;omega),by unfold half gap at e ⊢;omega⟩
  have r : half i%73728=44434 := w.call.1
  exact ⟨.inr ⟨by unfold half at r;omega,w⟩,w.check.2.1⟩

def Early (v u p : ℕ) :=
  3*v ≤ 399+3888*p ∧ price u ≤ 599+5832*p ∧ 512*u < 9*gap p ∧
  ¬ReachesOne (2024+19683*p) ∧ ¬ReachesOne (2021+19683*p)

theorem small (w : Site rank (gap p) (gap q)) (h : Gap p v u) (ne : p≠q) :
    Early v u p := by
  have e : gap p ≠ gap q := by unfold gap;omega
  have t:=(w.order.resolve_left e).1
  have r:=w.low _ w.first.valid.1 w.first.valid.2 t
  let z:=25+243*p
  have y : PowerGapThree.Test ReachesOne z := (PowerGapThree.buyer invariant p).mp r
  have g:=PowerFirstCover.failure w.first.split
    (x:=81*z-1) (y:=81*z-4) (fun _ k => PowerGapThree.buyer k p)
  have l : ¬ReachesOne (81*z-1) := fun a => g ⟨a,y.mp a⟩
  have m : ¬ReachesOne (81*z-4) := fun a => l (y.mpr a)
  have f : ¬ReachesOne (16*z-1) :=
    fun a => l ((PowerGapThree.source invariant (by unfold z;omega)).mp a)
  have a:=h.1.2.2.1 f
  have b:=PowerSixTariff.floor u
  rw [show 81*z-1=2024+19683*p by unfold z;omega] at l
  rw [show 81*z-4=2021+19683*p by unfold z;omega] at m
  exact ⟨by omega,by omega,by unfold gap;omega,l,m⟩

theorem top : PowerHeightFloor.Back rank PowerOwnerRelease.price 557 := by
  have h : PowerHeightFloor.Back rank PowerSixtyFourthRank.rank 88 :=
    PowerActualFloor.ray push.plan _ rfl
  exact PowerHeightFloor.join h PowerActualFloor.to_current

theorem funds {U : ℕ → ℕ} {k a b : ℕ}
    (back : PowerHeightFloor.Back U PowerOwnerRelease.price k) (w : Site U a b)
    (z : ¬Q ReachesOne b) :
    Funds ReachesOne a (2^(k+2131)) ∧ Funds ReachesOne b (2^(k+2131)) := by
  have a':=w.first.active
  have b' : Active U b := ⟨w.valid,_,invariant,w.low,z⟩
  exact ⟨fun _ p g => PowerActualFloor.bound back invariant one a'
    (w.first.earlier invariant) p g,
    fun _ p g => PowerActualFloor.bound back invariant one b' w.low p g⟩

def Caps (a n i j p q : ℕ) :=
  (Funds ReachesOne (buyer a) (2^2512) ∧ Funds ReachesOne (buyer n) (2^2512)) ∧
  (Funds ReachesOne (half i) (2^2600) ∧ Funds ReachesOne (half j) (2^2600)) ∧
  (Funds ReachesOne (gap p) (2^2688) ∧ Funds ReachesOne (gap q) (2^2688))

theorem coupled (t : i=j → Step push.plan (half i) (gap p) (gap q))
    (e : p≠q → Early v u p) (f : i≠j → 3*v ≤ 399+1944*i)
    (r : Late v (25+243*q)) :
    p=q ∨ (i≠j ∧ 3*v ≤ 399+1944*i ∧ 3*v ≤ 399+3888*p ∧ 2*q < p) := by
  by_cases z : p=q
  · exact .inl z
  have l:=(e z).1
  unfold Late at r
  have h : i≠j := by
    intro w
    have a : gap p ≤ gap q := by
      rcases t w with a|a
      · exact (a.1.trans a.2.symm).le
      exact a.2.2.2.1
    unfold gap at a
    omega
  exact .inr ⟨h,f h,l,by omega⟩

structure Required (H : ℕ → ℕ) (n c s d b v t u a i j p q : ℕ) : Prop where
  previous : PowerSixtyFourthFirst.Required H n c s d b v t u a i j
  current : Site rank (gap p) (gap q)
  need : Demand (gap p) ∧ Demand (gap q)
  move : i=2*p ∨ (i%2=1 ∧ Moved push.plan (half i) (gap p))
  size : gap p < 2^88*half i
  together : i=j → Step push.plan (half i) (gap p) (gap q)
  bound : Gap p v u ∧ Gap q v u
  small : p≠q → Early v u p
  same : Late v (25+243*p) → p=q
  distinct : Late v (25+243*q) →
    p=q ∨ (i≠j ∧ 3*v ≤ 399+1944*i ∧ 3*v ≤ 399+3888*p ∧ 2*q < p)
  late : Late v (25+243*q) → Pinned b v t u q
  caps : Caps a n i j p q
  blocked : Bar n c s d (gap q) ∧ Bar n c s d (half j)
  apart : s≠gap q ∧ d≠gap q ∧ s≠half j ∧ d≠half j

theorem gather (h : PowerSixtyFourthFirst.Required H n c s d b v t u a i j)
    (z : ¬Q ReachesOne (half j)) (e : ¬Q ReachesOne (buyer n))
    (y : ¬ReachesOne (6*t+1)) :
    ∃ p q, Required H n c s d b v t u a i j p q ∧ ¬Q ReachesOne (gap q) := by
  have w:=h.window.current
  obtain ⟨c',d',o,k⟩:=PowerFirstTrack.next_site push.plan w.valid z
  have g : Active rank d' := ⟨o.valid,ReachesOne,invariant,o.low,k⟩
  have l:=PowerOneTwentyEighthRank.residue o.first.active
  have m:=PowerOneTwentyEighthRank.residue g
  obtain ⟨p,rfl⟩ : ∃ p, c'=gap p := ⟨c'/73728,by unfold gap;omega⟩
  obtain ⟨q,rfl⟩ : ∃ q, d'=gap q := ⟨d'/73728,by unfold gap;omega⟩
  have r:=move w.first o.first
  have f:=h.previous.gaps p o.first.split
  have u':=small o f
  have y' : i=j → Step push.plan (half i) (gap p) (gap q) := by
    intro eq
    subst i
    exact PowerFirstTrack.advance (R:=push.plan) w.first o z k
  have a':=h.previous.previous.previous.context
  refine ⟨p,q,⟨h,o,⟨PowerOneTwentyEighthRank.exact_demand.mp o.first.active,
    PowerOneTwentyEighthRank.exact_demand.mp g⟩,r.1,r.2,y',⟨f,h.previous.gaps q o.split⟩,
    u',?_,coupled y' u' (fun i' => (h.window.small i').1),
    PowerGapPrice.pin h.previous y o.split,⟨funds PowerActualFloor.to_old h.window.old e,
    funds PowerActualFloor.to_current w z,funds top o k⟩,
    ⟨barred a' o.valid k,barred a' w.valid z⟩,?_⟩,k⟩
  · intro late
    by_contra ne
    have val:=(u' ne).1
    unfold Late at late
    omega
  have ps:=PowerSixCallers.paper_profile a'.paper
  have pd:=Row314MixedRank.profile a'.mixed
  unfold gap half
  omega

theorem forced (pos : 0<x) (no : ¬ReachesOne x) (H : ℕ → ℕ) :
    ∃ n c s d b v t u a i j p q, Required H n c s d b v t u a i j p q ∧
      ¬Q ReachesOne (gap q) ∧ ¬Q ReachesOne (half j) ∧ Miss ReachesOne n c s d ∧
      ¬Q ReachesOne b ∧ ¬ReachesOne (6*v+1) ∧ ¬ReachesOne (6*t+1) := by
  obtain ⟨n,c,s,d,k,g⟩:=PowerSixCallers.pick invariant one pos no
  obtain ⟨v,u,w,l,r⟩:=PowerSixJoint.joint invariant one k g H
  obtain ⟨t,h,o⟩:=PowerSixRouted.reduce invariant one w l r
  obtain ⟨b,j',m⟩:=PowerHeadJoint.bundle h o
  obtain ⟨a,i,j,f,y⟩:=PowerSixtyFourthFirst.gather j' g.1
  obtain ⟨p,q,z,bad⟩:=gather (a:=a) (i:=i) ⟨j',f⟩ y g.1 o
  exact ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,z,bad,y,g,m,l,o⟩

def Solve (H : ℕ → ℕ) := ∀ n c s d b v t u a i j p q,
    Required H n c s d b v t u a i j p q →
    Q ReachesOne (gap q) ∨ Q ReachesOne (half j) ∨ ¬Miss ReachesOne n c s d ∨
      Q ReachesOne b ∨ ReachesOne (6*v+1) ∨ ReachesOne (6*t+1)

theorem open_steps_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Solve H := by
  constructor
  · intro h _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact .inr (.inr (.inr (.inr (.inl (collatz_of_open_steps h.1 h.2 _ (by omega))))))
  intro h
  apply open_steps_of_collatz
  intro x pos
  by_contra no
  obtain ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,f,z,k,y,m,l,r⟩:=forced pos no H
  rcases h n c s d b v t u a i j p q f with e|e|e|e|e|e
  · exact z e
  · exact k e
  · exact e y
  · exact m e
  · exact l e
  exact r e

#print axioms move
#print axioms small
#print axioms top
#print axioms funds
#print axioms coupled
#print axioms gather
#print axioms forced
#print axioms open_steps_iff
end CollatzConjecture.PowerOneTwentyEighthFirst
