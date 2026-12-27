import Collatz.Ledger.PowerFirstRay
import Collatz.Ledger.PowerGapThree

/-!
# Simultaneous bounds from any number of different first comparisons

No common separator of three or more pairs is required. If a pair
can be separated by any invariant, at least one endpoint fails to
reach 1. The same ordinary and unit minima must fit every such cut.
-/
namespace CollatzConjecture.PowerFirstCover
open PowerPairTransfer (Inv)
open PowerFirstRay (Split First)
open PowerSixOrder (Below)
open PowerSixTariff (price)
open PowerSixShort (turn)
open PowerGapThree (High)
open PowerBoundaryQuartet (halves)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 78000
set_option maxHeartbeats 119000000

variable {P : ℕ → Prop} {x y b i j v u : ℕ}

def half (i : ℕ) := 7570+36864*i
def gap (j : ℕ) := 7570+73728*j

theorem one : ReachesOne 1 := ⟨0,rfl⟩

theorem at_one (inv : Inv P) (p : ReachesOne x) : P x ↔ P 1 := by
  obtain ⟨k,h⟩:=(reachesOne_iff_shortcut x).mp p
  have t : P x ↔ P (shortcutStep^[k] x) := PowerWindowCenter.moved inv x k
  rwa [h] at t

theorem failure (s : Split b) (e : ∀ P, PowerPairTransfer.Inv P → (Q P b ↔ (P x ↔ P y))) :
    ¬(ReachesOne x ∧ ReachesOne y) := by
  obtain ⟨P,i,w⟩:=s
  exact fun both => w ((e P i).mpr ((at_one i both.1).trans (at_one i both.2).symm))

theorem physical (s : Split b) : ¬(ReachesOne b ∧ ReachesOne (9*b-1)) :=
  failure s (fun _ _ => Iff.rfl)

theorem rewrite_half (inv : Inv P) (i : ℕ) :
    Q P (half i) ↔ (P (399+1944*i) ↔ P (4042+19683*i)) := by
  have a:=PowerThirtySecondRank.normalize inv (2*i)
  rw [show 7570+18432*(2*i)=half i by unfold half;omega] at a
  apply a.trans
  have q:=turn inv (x:=399+1944*i) (y:=599+2916*i) (by omega) (by omega)
  have p:=turn inv (x:=599+2916*i) (y:=899+2187*(2*i)) (by omega) (by omega)
  have h:=halves inv (4042+19683*i)
  rw [show 2*(4042+19683*i)=8084+19683*(2*i) by omega] at h
  exact iff_congr (q.trans p).symm h

def Half (i v u : ℕ) :=
  6*v+1 ≤ 4042+19683*i ∧ price u ≤ 4042+19683*i ∧
  8192*v < 729*half i ∧ 2048*u < 243*half i ∧
  (¬ReachesOne (399+1944*i) →
    3*v ≤ 399+1944*i ∧ price u ≤ 599+2916*i ∧ 512*u < 9*half i)

def Gap (j v u : ℕ) :=
  PowerGapThree.Bounds ReachesOne (25+243*j) v (price u) ∧
  512*v < 27*gap j ∧ 4096*u < 243*gap j ∧
  (v=399+3888*j → ∃ k, j=6+8*k ∧ High (1483+1944*k) ∧
    ¬ReachesOne (6*(23727+31104*k)+1))

theorem lower (l : Below ReachesOne v) (f : Row314UnitCore.First ReachesOne (price u))
    (h : ¬ReachesOne (399+1944*i)) :
    3*v ≤ 399+1944*i ∧ price u ≤ 599+2916*i ∧ 512*u < 9*half i := by
  have a : 3*v ≤ 399+1944*i := by
    by_contra! g
    exact h (PowerSixTriple.interval invariant one l (by omega) g)
  have r : price u ≤ 599+2916*i := by
    by_contra! g
    exact h ((turn invariant (y:=599+2916*i) (by omega) (by omega)).mpr
      ((f.prior _ (by omega) (by omega) g).mpr one))
  have b:=PowerSixTariff.floor u
  exact ⟨a,r,by unfold half;omega⟩

theorem bounds (l : Below ReachesOne v) (f : Row314UnitCore.First ReachesOne (price u))
    (s : Split (half i)) : Half i v u := by
  have a : ¬(ReachesOne (399+1944*i) ∧ ReachesOne (4042+19683*i)) :=
    failure s (fun _ inv => rewrite_half inv i)
  have b:=PowerSixTariff.floor u
  have q:=lower (i:=i) l f
  by_cases p : ReachesOne (399+1944*i)
  · have z : ¬ReachesOne (4042+19683*i) := fun h => a ⟨p,h⟩
    have y : 6*v+1 ≤ 4042+19683*i := by
      by_contra! h
      exact z (PowerSixFunds.ones invariant one l (by omega) h)
    have r : price u ≤ 4042+19683*i := by
      by_contra! h
      exact z ((f.prior _ (by omega) (by omega) h).mpr one)
    exact ⟨y,r,by unfold half;omega,by unfold half;omega,q⟩
  have:=q p
  exact ⟨by omega,by omega,by unfold half;omega,by unfold half;omega,q⟩

theorem balance (l : Below ReachesOne v) (f : Row314UnitCore.First ReachesOne (price u))
    (s : Split (gap j)) : Gap j v u := by
  have a : ¬(ReachesOne (81*(25+243*j)-1) ∧ ReachesOne (81*(25+243*j)-4)) :=
    failure s (fun _ inv => PowerGapThree.buyer inv j)
  have g : ReachesOne (16*(25+243*j)-1) → ¬PowerGapThree.Test ReachesOne (25+243*j) := by
    intro h r
    have y:=(PowerGapThree.source invariant (z:=25+243*j) (by omega)).mp h
    exact a ⟨y,r.mp y⟩
  have b : PowerGapThree.Bounds ReachesOne (25+243*j) v (price u) := by
    by_cases w : ReachesOne (16*(25+243*j)-1)
    · exact PowerGapThree.limits invariant one (by omega) l f (g w)
    have q:=PowerGapThree.source_small invariant one (z:=25+243*j) (by omega) l f w
    exact ⟨by omega,by omega,fun _ => q,fun _ => by omega,fun _ => by omega⟩
  have w:=PowerSixTariff.floor u
  have q:=b.1
  have r:=b.2.1
  refine ⟨b,by unfold gap;omega,by unfold gap;omega,?_⟩
  intro e
  subst v
  have h:=PowerSixTriple.source invariant one l (by omega)
  rw [show 399+3888*j=16*(25+243*j)-1 by omega] at h
  exact PowerGapThree.need_at_index invariant one j l
    (fun y => g h ((PowerGapThree.buyer invariant j).mp y))

#print axioms one
#print axioms at_one
#print axioms failure
#print axioms physical
#print axioms rewrite_half
#print axioms lower
#print axioms bounds
#print axioms balance
end CollatzConjecture.PowerFirstCover
