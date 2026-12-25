import Collatz.Ledger.PowerPhaseDirection
import Collatz.Ledger.PowerLeftDiamond

/-!
# Selecting a path at each positive input

Earlier in this induction means smaller input to the directed positive
comparison. Distinctly, all three paths are strictly cheaper in the physical
left order. These two facts are separated in the statements below.
-/

namespace CollatzConjecture.PowerPhaseRay
open PowerPhaseDirection (F Lift Group Arrow lift)
open PowerPhaseTrits (rate paid)
open PowerPhaseRoutes (Source)
open PowerLeftAdjacent (ask)
open PowerCofactorJoins (left)
open PowerLeftWalk (edge)
open PowerLeftFocus (Prior cost toll strict_iff)
open PowerTradedRank (rank)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 5500000
set_option maxRecDepth 65000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {w v u : ℕ}

private theorem invariant : Inv ReachesOne := fun n =>
  (reachesOne_iff_shortcut n).trans
    ((shortcutReachesOne_step_iff n).symm.trans (reachesOne_iff_shortcut _).symm)

theorem earlier (i : Inv P) (p : 0<w) (l : Prior P 0 (ask w)) :
    Q P (left (ask w)) := by
  apply PowerPhaseTrits.paid i p (by decide : 1<3)
  intro u s
  simpa only [edge,pow_zero,one_mul] using l u s.1 s.2.1

theorem strict (p : 0<w) : cost 0 (ask w)<toll 0 (ask w) := by
  apply (strict_iff 0 (by unfold ask;positivity : 0<ask w)).mpr
  intro P i l
  simpa only [edge,pow_zero,one_mul] using earlier i p l

private theorem pull_three {M : ℕ} (l : Prior P 1 v)
    (e : 3*v=M) (a : 0<u) (b : u<M) (c : u%3=0) : Q P (left u) := by
  obtain ⟨t,f⟩:=Nat.dvd_of_mod_eq_zero c
  rw [f]
  have p : 0<t := by omega
  have h : t<v := by omega
  exact l t p h

theorem shifted (p : 0<w) (e : 3*v=ask w) : cost 1 v<toll 1 v := by
  have y : 0<v := by
    have a : 0<ask w := by unfold ask;positivity
    rw [← e] at a
    clear e;omega
  apply (strict_iff 1 y).mpr
  intro P i l
  rw [edge,pow_one,e]
  apply PowerPhaseTrits.paid i p (by decide : 0<3)
  intro u s
  exact pull_three l e s.1 s.2.1 s.2.2.1

theorem actual (p : 0<w) (i : Inv P) (l : Below rank P (left (ask w))) :
    Q P (left (ask w)) :=
  earlier i p (PowerLeftDifference.left_prior (by unfold ask;positivity) l)

theorem four (i : Inv P) (u : ℕ) : F P (4*u) ↔ F P (3*u) := by
  unfold F
  rw [mul_left_comm (3^170) 4 u,mul_left_comm (3^170) 3 u]
  exact PowerRayUniversal.two i _

theorem small (i : Inv P) (h : Lift P (3*u)) : Lift P (4*u) := by
  intro a
  rw [show 2*(4*u)=4*(2*u) by omega,four i,show 3*(2*u)=2*(3*u) by omega]
  exact h ((four i u).mp a)

def Before (P : ℕ → Prop) (w : ℕ) := ∀ u, 0<u → u<w → Lift P u

def Choose (P : ℕ → Prop) := ∀ w, 0<w → ¬4∣w → Before P w → F P w →
    ∃ r, r<3 ∧ Group P r (2*w)

theorem all (i : Inv P) (f : Choose P) (w : ℕ) : Lift P w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases b : w=0
    · subst w;simp [Lift]
    by_cases g : 4∣w
    · obtain ⟨v,rfl⟩:=g
      exact small i (ih (3*v) (by omega))
    have p : 0<w := by omega
    intro a
    obtain ⟨r,o,l⟩:=f w p g (fun u _ h => ih u h) a
    exact lift i p o l a

theorem up (i : Inv P) (f : ∀ w, Lift P w) : PowerRayDirected.Up P 170 := by
  intro x a
  have b:=f (2*x) (f x a)
  rw [show 2*(2*x)=4*x by omega] at b
  have h:=(four i x).mp b
  unfold PowerRayDirected.A
  rw [pow_succ 3 170,mul_assoc]
  exact h

theorem sufficient (f : Choose ReachesOne) : NoNontrivialCycle ∧ NoDivergentOrbit :=
  PowerHart.up (up invariant (all invariant f))

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ P : ℕ → Prop, Inv P → Choose P := by
  refine ⟨fun ok P i w _ _ _ _ => ⟨1,by decide,?_⟩,fun h => sufficient (h _ invariant)⟩
  intro u h
  have p:=h.1
  have b:=PowerWalkRank.Plan.full ok i (by omega : 0<3^40*u-1) (by omega : 0<3^42*u-5)
  unfold Arrow
  split
  · exact b.mp
  exact b.mpr

theorem must_split (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ∃ w, 0<w ∧ ¬4∣w ∧ Before ReachesOne w ∧ F ReachesOne w ∧ ¬F ReachesOne (2*w) ∧
      ∀ r, r<3 → ∃ u, Source rate r (2*w) u ∧ ¬Arrow ReachesOne u := by
  classical
  have g : ∃ w, ¬ Lift ReachesOne w := by
    by_contra! h
    exact bad (PowerHart.up (up invariant h))
  let w:=Nat.find g
  have a : ¬Lift ReachesOne w := Nat.find_spec g
  have p : 0<w := Nat.pos_of_ne_zero (by intro z; rw [z] at a; simp [Lift] at a)
  have l : Before ReachesOne w := fun u _ b => of_not_not (Nat.find_min g b)
  have t : ¬4∣w := by
    rintro ⟨v,b⟩
    have h:=small invariant (l (3*v) (by omega) (by omega))
    exact a (b.symm ▸ h)
  obtain ⟨f,d⟩:=not_imp.mp a
  exact ⟨w,p,t,l,f,d,PowerPhaseDirection.contrary invariant p a⟩

#print axioms strict
#print axioms shifted
#print axioms actual
#print axioms small
#print axioms all
#print axioms up
#print axioms sufficient
#print axioms open_steps_iff
#print axioms must_split
end CollatzConjecture.PowerPhaseRay
