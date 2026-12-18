import Collatz.Ledger.PowerSixReturn

/-!
# Strict reductions of odd addresses

A retraction on odd indices retains the label of the target. Iteration
of the four elementary reductions terminates by ordinary descent.
-/
namespace CollatzConjecture.PowerSixRedirect
open PowerPairTransfer (Inv)
open PowerSixOrbit (Primitive)
open PowerSixExit (out cross)
open PowerSixReturn (push_one push_two)
open PowerSixOrder (shift Below)
set_option maxRecDepth 74000
set_option maxHeartbeats 90000000

variable {P : ℕ → Prop} {x y v u : ℕ}

structure Route where
  dest : ℕ → ℕ
  odd : ∀ {x}, x%2=1 → dest x%2=1
  down : ∀ {x}, x%2=1 → dest x ≤ x
  stable : ∀ {x}, x%2=1 → dest (dest x) = dest x
  same : ∀ {P : ℕ → Prop} {x}, Inv P → x%2=1 → (P (6*dest x+1) ↔ P (6*x+1))

def Route.Fixed (r : Route) (x : ℕ) := x%2=1 ∧ r.dest x=x

theorem Route.fixed (r : Route) (o : x%2=1) : r.Fixed (r.dest x) :=
  ⟨r.odd o,r.stable o⟩

theorem Route.first (r : Route) (inv : Inv P) (one : P 1) (l : Below P v)
    (o : v%2=1) (n : ¬P (6*v+1)) : r.Fixed v := by
  have d:=r.down o
  refine ⟨o,?_⟩
  by_contra z
  exact n ((r.same inv o).mp (PowerSixFunds.ones inv one l (by omega) (by omega)))

def step (x : ℕ) : ℕ :=
  if x%18=17 then 16*(x/18)+15
  else if x%64=13 then out x
  else if x%512=239 then 227+243*(x/256)
  else if x%4374=3143 then 2943+4096*(x/4374)
  else x

def Clear (x : ℕ) :=
  x%18≠17 ∧ x%64≠13 ∧ x%512≠239 ∧ x%4374≠3143

theorem stop (x : ℕ) : step x=x ↔ Clear x := by
  unfold step Clear
  split_ifs <;> try unfold out
  all_goals omega

theorem falls (x : ℕ) : step x ≤ x := by
  unfold step
  split_ifs <;> try unfold out
  all_goals omega

theorem odd (o : x%2=1) : step x%2=1 := by
  unfold step
  split_ifs <;> try unfold out
  all_goals omega

theorem same (inv : Inv P) (x : ℕ) : P (6*step x+1) ↔ P (6*x+1) := by
  unfold step
  split
  · rename_i h
    have a:=shift inv (x/18)
    rwa [show 18*(x/18)+17=x by omega] at a
  split
  · exact (cross inv (by omega)).symm
  split
  · exact (push_one inv (by omega)).symm
  split
  · exact (push_two inv (by omega)).symm
  exact Iff.rfl

def dest (x : ℕ) : ℕ :=
  if _h : step x < x then dest (step x) else x
termination_by x

theorem bounds (o : x%2=1) :
    dest x%2=1 ∧ dest x ≤ x ∧ Clear (dest x) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [dest]
    split
    · rename_i h
      obtain ⟨q,a,s⟩:=ih _ h (odd o)
      exact ⟨q,a.trans h.le,s⟩
    have d:=falls x
    exact ⟨o,le_rfl,(stop x).mp (by omega)⟩

theorem fixed_iff (o : x%2=1) : dest x=x ↔ Clear x := by
  refine ⟨fun h => h ▸ (bounds o).2.2,?_⟩
  intro r
  rw [dest,dite_eq_right (by rw [(stop x).mpr r];omega)]

theorem label (inv : Inv P) (x : ℕ) : P (6*dest x+1) ↔ P (6*x+1) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [dest]
    split
    · exact (ih _ (by assumption)).trans (same inv _)
    exact Iff.rfl

def route : Route where
  dest := dest
  odd o := (bounds o).1
  down o := (bounds o).2.1
  stable o := (fixed_iff (bounds o).1).mpr (bounds o).2.2
  same inv _ := label inv _

theorem clean (f : route.Fixed x) : Clear x := (fixed_iff f.1).mp f.2

theorem primitive (f : route.Fixed x) : Primitive x := by
  have o:=f.1
  have a:=(clean f).1
  exact ⟨o,by omega⟩

theorem one_step (x : ℕ) : dest (step x)=dest x := by
  by_cases h : step x < x
  · exact (show dest x=dest (step x) by rw [dest,dite_eq_left h]).symm
  have:=falls x
  rw [show step x=x by omega]

theorem common (r : x%192=13) : 32*dest x ≤ 27*x+1 := by
  have a:=bounds (odd (x:=x) (by omega))
  have e : step x=out x := by unfold step;split_ifs <;> omega
  rw [one_step,e] at a
  unfold out at a
  omega

#print axioms Route.fixed
#print axioms Route.first
#print axioms stop
#print axioms falls
#print axioms odd
#print axioms same
#print axioms bounds
#print axioms fixed_iff
#print axioms label
#print axioms clean
#print axioms primitive
#print axioms one_step
#print axioms common
end CollatzConjecture.PowerSixRedirect
