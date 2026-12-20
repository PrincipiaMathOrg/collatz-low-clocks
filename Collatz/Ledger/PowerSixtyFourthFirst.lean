import Collatz.Ledger.PowerFirstTrack
import Collatz.Ledger.PowerSixtyFourthRank

/-!
# Both minima of the sixty-fourth rank with all prior orders

The first transition follows an actual certificate edge or stays.
The actual ReachesOne buyer has its own demand and strict earlier
calls. When it differs from the universal first, the latter pays
the much smaller index bound on the lower arm.
-/
namespace CollatzConjecture.PowerSixtyFourthFirst
open PowerHeadJoint (Bundle)
open PowerFirstTrack (Site Step)
open PowerFirstRay (First Split Moved)
open PowerFirstCover (Half half one)
open PowerHeightSlice (buyer)
open PowerSixTariff (price)
open PowerSixtyFourthRank (rank push Demand)
open Row314CriticalTransfer (Active Valid)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 112000
set_option maxHeartbeats 165000000
set_option exponentiation.threshold 10000

variable {H : ℕ → ℕ} {n c s d b v t u x a i j : ℕ}

structure Window (a n i j v u : ℕ) : Prop where
  old : Site PowerThirtySecondRank.rank (buyer a) (buyer n)
  current : Site rank (half i) (half j)
  need : Demand (half i) ∧ Demand (half j)
  move : a=2*i ∨ (a%2=1 ∧ Moved push.plan (buyer a) (half i))
  size : half i < 2^88*buyer a
  together : a=n → Step push.plan (buyer a) (half i) (half j)
  bound : Half i v u ∧ Half j v u
  small : i≠j → 3*v ≤ 399+1944*i ∧ price u ≤ 599+2916*i ∧ 512*u < 9*half i

theorem start (p : 0<x) (z : ¬ReachesOne x) (H : ℕ → ℕ) :
    ∃ n c s d b v t u, Bundle H n c s d b v t u ∧
      ¬ReachesOne (6*v+1) ∧ ¬ReachesOne (6*t+1) ∧ ¬Q ReachesOne b ∧
      ¬Q ReachesOne (buyer n) := by
  obtain ⟨n,c,s,d,k,g⟩:=PowerSixCallers.pick invariant one p z
  obtain ⟨v,u,w,l,r⟩:=PowerSixJoint.joint invariant one k g H
  obtain ⟨t,h,o⟩:=PowerSixRouted.reduce invariant one w l r
  obtain ⟨b,j,a⟩:=PowerHeadJoint.bundle h o
  exact ⟨n,c,s,d,b,v,t,u,j,l,o,a,g.1⟩

theorem move (f : First PowerThirtySecondRank.rank (buyer a))
    (h : First rank (half i)) :
    (a=2*i ∨ (a%2=1 ∧ Moved push.plan (buyer a) (half i))) ∧
      half i < 2^88*buyer a := by
  rcases PowerFirstRay.successor (R:=push.plan) f h with e|w
  · exact ⟨.inl (by unfold half buyer at e;omega),by unfold half buyer at e ⊢;omega⟩
  have r : buyer a%36864=26002 := w.call.1
  exact ⟨.inr ⟨by unfold buyer at r;omega,w⟩,w.check.2.1⟩

theorem small (w : Site rank (half i) (half j)) (h : Half i v u) (ne : i≠j) :
    3*v ≤ 399+1944*i ∧ price u ≤ 599+2916*i ∧ 512*u < 9*half i := by
  have e : half i ≠ half j := by unfold half;omega
  have t:=(w.order.resolve_left e).1
  have q:=w.low _ w.first.valid.1 w.first.valid.2 t
  have y:=(PowerFirstCover.rewrite_half invariant i).mp q
  have g:=PowerFirstCover.failure w.first.split
    (x:=399+1944*i) (y:=4042+19683*i) (fun _ k => PowerFirstCover.rewrite_half k i)
  exact h.2.2.2.2 (fun p => g ⟨p,y.mp p⟩)

theorem gather (q : Bundle H n c s d b v t u) (z : ¬Q ReachesOne (buyer n)) :
    ∃ a i j, Window a n i j v u ∧ ¬Q ReachesOne (half j) := by
  have w : Valid (buyer n) := ⟨by unfold buyer;omega,by unfold buyer;omega⟩
  obtain ⟨y,h⟩:=PowerFirstRay.first PowerThirtySecondRank.rank w ⟨_,invariant,z⟩
  have r:=PowerThirtySecondRank.residue h.active
  obtain ⟨a,rfl⟩ : ∃ a, y=buyer a := ⟨y/18432,by unfold buyer;omega⟩
  have old:=PowerFirstTrack.site PowerThirtySecondRank.stage.level.sep h w
    q.previous.previous.context.three z
  obtain ⟨c',d',o,e⟩:=PowerFirstTrack.next_site push.plan w z
  have g : Active rank d' := ⟨o.valid,ReachesOne,invariant,o.low,e⟩
  have l:=PowerSixtyFourthRank.residue o.first.active
  have m:=PowerSixtyFourthRank.residue g
  obtain ⟨i,rfl⟩ : ∃ i, c'=half i := ⟨c'/36864,by unfold half;omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, d'=half j := ⟨d'/36864,by unfold half;omega⟩
  have t:=move h o.first
  have u':=q.halves i o.first.split
  refine ⟨a,i,j,⟨old,o,⟨PowerSixtyFourthRank.exact_demand.mp o.first.active,
    PowerSixtyFourthRank.exact_demand.mp g⟩,t.1,t.2,?_,⟨u',q.halves j o.split⟩,small o u'⟩,e⟩
  intro eq
  subst a
  exact PowerFirstTrack.advance (R:=push.plan) h o z e

structure Required (H : ℕ → ℕ) (n c s d b v t u a i j : ℕ) : Prop where
  previous : Bundle H n c s d b v t u
  window : Window a n i j v u

theorem forced (p : 0<x) (z : ¬ReachesOne x) (H : ℕ → ℕ) :
    ∃ n c s d b v t u a i j, Required H n c s d b v t u a i j ∧
      ¬Q ReachesOne (half j) ∧ ¬Q ReachesOne (buyer n) ∧ ¬Q ReachesOne b ∧
      ¬ReachesOne (6*v+1) ∧ ¬ReachesOne (6*t+1) := by
  obtain ⟨n,c,s,d,b,v,t,u,q,l,r,m,e⟩:=start p z H
  obtain ⟨a,i,j,h,y⟩:=gather q e
  exact ⟨n,c,s,d,b,v,t,u,a,i,j,⟨q,h⟩,y,e,m,l,r⟩

def Solve (H : ℕ → ℕ) := ∀ n c s d b v t u a i j, Required H n c s d b v t u a i j →
    Q ReachesOne (half j) ∨ Q ReachesOne (buyer n) ∨ Q ReachesOne b ∨
      ReachesOne (6*v+1) ∨ ReachesOne (6*t+1)

theorem open_steps_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Solve H := by
  constructor
  · intro h _ _ _ _ _ _ _ _ _ _ _ _
    exact .inr (.inr (.inr (.inl (collatz_of_open_steps h.1 h.2 _ (by omega)))))
  intro h
  apply open_steps_of_collatz
  intro x p
  by_contra z
  obtain ⟨n,c,s,d,b,v,t,u,a,i,j,q,k,y,m,l,r⟩:=forced p z H
  rcases h n c s d b v t u a i j q with e|e|e|e|e
  · exact k e
  · exact y e
  · exact m e
  · exact l e
  exact r e

#print axioms start
#print axioms move
#print axioms small
#print axioms gather
#print axioms forced
#print axioms open_steps_iff
end CollatzConjecture.PowerSixtyFourthFirst
