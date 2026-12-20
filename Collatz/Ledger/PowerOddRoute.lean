import Collatz.Ledger.PowerOddExit

/-!
# Extend a label-preserving reduction, retaining all its previous moves

First go to the previous destination. Permit a new short exit only
there. Repeat to a fixed odd index. An additional observation may
use any finite number of ordinary shortcuts chosen at the current
input. Its odd index is computed by the preceding normal form.
-/
namespace CollatzConjecture.PowerOddRoute
open PowerPairTransfer (Inv)
open PowerSixRedirect (Route route)
open PowerPositivePool (Respects)
open PowerOddNormal (normal)
open PowerOddExit (Same hop)
open PowerWindowCenter (moved)
set_option maxRecDepth 104000
set_option maxHeartbeats 150000000

structure Rule where
  send : ℕ → ℕ
  step : ∀ ⦃x⦄, x%2=1 → send x%2=1 ∧ send x≤x ∧ Same x (send x)

variable {P : ℕ → Prop} {x y t z : ℕ}

namespace Rule
variable (F : Rule)

def endAt (x : ℕ) : ℕ :=
  if _h : F.send x < x then endAt (F.send x) else x
termination_by x
decreasing_by omega

theorem stops (o : x%2=1) :
    F.endAt x%2=1 ∧ F.endAt x ≤ x ∧ F.send (F.endAt x)=F.endAt x ∧ Same x (F.endAt x) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    have a:=F.step o
    rw [endAt]
    split
    · rename_i d
      obtain ⟨h,g,z,w⟩:=ih _ d a.1
      exact ⟨h,g.trans a.2.1,z,fun _ i => (a.2.2 _ i).trans (w _ i)⟩
    exact ⟨o,le_rfl,by have:=a.2.1;omega,fun _ _ => Iff.rfl⟩

theorem fixed (o : x%2=1) : F.endAt x=x ↔ F.send x=x := by
  constructor
  · intro e
    simpa only [e] using (F.stops o).2.2.1
  intro h
  rw [endAt,dite_eq_right (by omega)]

def collapse : Route where
  dest := F.endAt
  odd o := (F.stops o).1
  down o := (F.stops o).2.1
  stable o := (F.fixed (F.stops o).1).mpr (F.stops o).2.2.1
  same i o := ((F.stops o).2.2.2 _ i).symm

def after (R : Route) : Rule where
  send x := if R.dest x=x then F.send x else R.dest x
  step := by
    intro x o
    split
    · exact F.step o
    exact ⟨R.odd o,R.down o,fun _ i => (R.same i o).symm⟩

def extend (R : Route) := (F.after R).collapse

theorem through (R : Route) (o : x%2=1) :
    (F.extend R).dest (R.dest x)=(F.extend R).dest x := by
  by_cases q : R.dest x=x
  · rw [q]
  have d : (F.after R).send x=R.dest x := by simp only [after,ite_eq_right q]
  change (F.after R).endAt (R.dest x)=(F.after R).endAt x
  symm
  rw [endAt,dite_eq_left (by rw [d];exact lt_of_le_of_ne (R.down o) q),d]

theorem retains (R : Route) (p : Respects R) : Respects (F.extend R) := by
  intro x
  by_cases o : x%2=1
  · have w:=PowerSixOrbit.base o
    rw [← F.through R w.1.1,p x,F.through R o]
  rw [PowerSixOrbit.core,dite_eq_right (by omega)]

theorem exact_fixed (R : Route) :
    (F.extend R).Fixed x ↔ R.Fixed x ∧ F.send x=x := by
  constructor
  · intro h
    have eq:=((F.after R).fixed h.1).mp h.2
    change (if R.dest x=x then F.send x else R.dest x)=x at eq
    split at eq
    · exact ⟨⟨h.1,by assumption⟩,eq⟩
    contradiction
  rintro ⟨h,g⟩
  refine ⟨h.1,((F.after R).fixed h.1).mpr ?_⟩
  simp only [after,h.2,ite_true,g]

end Rule

def exits : Rule where
  send := hop
  step := by
    intro x o
    rcases PowerOddExit.hop_spec x with ⟨_,e⟩|⟨a,b,c⟩
    · rw [e];exact ⟨o,le_rfl,fun _ _ => Iff.rfl⟩
    exact ⟨a,b.le,c⟩

def base : Route := exits.extend route

theorem base_respects : Respects base :=
  exits.retains route PowerPositivePool.respects

theorem clean (a : base.Fixed x) : route.Fixed x ∧ PowerOddExit.Clear x := by
  obtain ⟨p,h⟩:=(exits.exact_fixed route).mp a
  refine ⟨p,?_⟩
  change hop x=x at h
  rcases PowerOddExit.hop_spec x with c|e
  · exact c.1
  exact (e.2.1.ne h).elim

def view (x i : ℕ) := normal (shortcutStep^[i] (6*x+1))

def best (x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => min (best x i) (view x (i+1))

theorem spec (o : x%2=1) (i : ℕ) :
    best x i%2=1 ∧ best x i≤x ∧ Same x (best x i) := by
  induction i with
  | zero => exact ⟨o,le_rfl,fun _ _ => Iff.rfl⟩
  | succ i ih =>
    rw [best]
    by_cases q : best x i ≤ view x (i+1)
    · rwa [min_eq_left q]
    rw [min_eq_right (by omega)]
    have p:=PowerHitMoment.pos (show 0<6*x+1 by omega) (i+1)
    exact ⟨PowerOddNormal.odd p,by omega,fun _ inv =>
      (moved inv _ _).trans (PowerOddNormal.same inv p)⟩

theorem at_view (o : x%2=1) (j k : ℕ) (l : j≤k) : best x k ≤ view x j := by
  induction k with
  | zero =>
    have e : j=0 := by omega
    subst j
    change x≤normal (6*x+1)
    exact (PowerOddNormal.fixed o).ge
  | succ k ih =>
    rw [best]
    rcases l.eq_or_lt with e|e
    · rw [e];exact min_le_right _ _
    exact (min_le_left _ _).trans (ih (by omega))

def inspect (H : ℕ → ℕ) : Rule where
  send x := best x (H x)
  step := by intro _ o;exact spec o _

def finish (H : ℕ → ℕ) : Route := (inspect H).extend base

theorem respects (H : ℕ → ℕ) : Respects (finish H) :=
  (inspect H).retains base base_respects

variable {H : ℕ → ℕ}

theorem retain (o : x%2=1) (H : ℕ → ℕ) :
    (finish H).dest (route.dest x)=(finish H).dest x := by
  have a:=(inspect H).through base (route.odd o)
  have b:=(inspect H).through base o
  have c : base.dest (route.dest x)=base.dest x := exits.through route o
  rw [c] at a
  exact a.symm.trans b

theorem kept (h : (finish H).Fixed x) :
    route.Fixed x ∧ PowerOddExit.Clear x ∧ ∀ i≤H x, x≤view x i := by
  obtain ⟨a,b⟩:=((inspect H).exact_fixed base).mp h
  have c:=clean a
  change best x (H x)=x at b
  exact ⟨c.1,c.2,fun i q => b.ge.trans (at_view h.1 i _ q)⟩

theorem floor (h : (finish H).Fixed x) (p : 1<x) (i : ℕ) (g : i≤H x) :
    let z:=shortcutStep^[i] (6*x+1)
    3*x≤z ∧ (z%3=1 → 6*x+1≤z) ∧ (z%3=2 → 9*x+1≤2*z) := by
  dsimp only
  have l:=(kept h).2.2 i g
  unfold view at l
  have z:=PowerHitMoment.pos (show 0<6*x+1 by omega) i
  by_contra! a
  apply l.not_gt
  apply PowerOddNormal.small p z
  omega

#print axioms Rule.stops
#print axioms Rule.fixed
#print axioms Rule.through
#print axioms Rule.retains
#print axioms Rule.exact_fixed
#print axioms base_respects
#print axioms clean
#print axioms spec
#print axioms at_view
#print axioms respects
#print axioms retain
#print axioms kept
#print axioms floor
end CollatzConjecture.PowerOddRoute
