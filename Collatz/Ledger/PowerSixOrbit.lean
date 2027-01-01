import Collatz.Ledger.PowerSixSingle
import Collatz.Ledger.PowerUnitEdge

/-!
# Two reductions of the address of a possible first unit failure

Strip the initial odd run to determine which adjacent pair agrees.
Separately, the exact three-step identity replaces 18t+17 by 16t+15
on the sixfold index. This replacement may be iterated.
-/
namespace CollatzConjecture.PowerSixOrbit
open PowerPairTransfer (Inv)
open PowerSixShort (turn)
open PowerSixTriple (lift hit)
open Row314UnitCore (First)
set_option maxRecDepth 64000
set_option maxHeartbeats 85000000

variable {P : ℕ → Prop} {a b m u v : ℕ}

def head (a : ℕ) : ℕ :=
  if h : 0 < a ∧ a%2=0 then 3*head (a/2) else a
termination_by a
decreasing_by omega

theorem odd (p : 0 < a) : head a%2=1 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    rw [head]
    split
    · have := ih (a/2) (by omega) (by omega)
      omega
    omega

theorem reduce (inv : Inv P) (p : 0 < a) (r : 0 < b) :
    P (b*a-1) ↔ P (b*head a-1) := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    rw [head]
    split
    · have d:=lift inv (Nat.mul_pos r (show 0 < a/2 by omega))
      rw [mul_left_comm 2,show 2*(a/2)=a by omega,mul_left_comm 3] at d
      exact d.trans (by
        rw [← Nat.mul_assoc,← Nat.mul_assoc]
        exact ih (a/2) (by omega) (by omega) (Nat.mul_pos r (show 0 < 3 by decide)))
    exact Iff.rfl

def middle (v : ℕ) := (3*v+1)/2
def early (v : ℕ) := (9*v+1)/2

theorem right (inv : Inv P) (o : v%2=1) (e : head (middle v)%4=1) :
    P (3*v) ↔ P (6*v+1) := by
  have h : 0 < middle v := by unfold middle;omega
  have a:=reduce inv h (show 0 < 2 by decide)
  have b:=reduce inv h (show 0 < 4 by decide)
  rw [show 2*middle v-1=3*v by unfold middle;omega] at a
  rw [show 4*middle v-1=6*v+1 by unfold middle;omega] at b
  let q:=head (middle v)
  have pq : 0 < q := by unfold q;omega
  have l:=lift inv pq
  have g:=lift inv (show 0 < 2*q by omega)
  rw [show 2*(2*q)=4*q by omega,show 3*(2*q)=2*(3*q) by omega] at g
  have j:=g.trans (lift inv (by omega))
  have w:=hit inv (x:=3*q) (by unfold q;omega)
  exact a.trans (l.trans (w.trans (j.symm.trans b.symm)))

theorem left (inv : Inv P) (o : v%2=1) (e : head (middle v)%4≠1) :
    P (3*v) ↔ P (middle v-1) := by
  have h : 0 < middle v := by unfold middle;omega
  have o':=odd h
  have a:=reduce inv h (show 0 < 2 by decide)
  have b:=reduce inv h (show 0 < 1 by decide)
  rw [show 2*middle v-1=3*v by unfold middle;omega] at a
  rw [one_mul,one_mul] at b
  exact a.trans ((lift inv (by omega)).trans
    ((hit inv (x:=head (middle v)) (by omega)).symm.trans b.symm))

theorem earlier (inv : Inv P) (o : v%2=1) : P (3*v) ↔ P (early v) :=
  turn inv (by omega) (by unfold early;omega)

def core (u : ℕ) : ℕ :=
  if h : u%18=17 then core (16*(u/18)+15) else u
termination_by u
decreasing_by omega

def Primitive (u : ℕ) := u%2=1 ∧ ¬9 ∣ u+1

theorem base (o : u%2=1) : Primitive (core u) ∧ core u ≤ u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rw [core]
    split
    · have h:=ih (16*(u/18)+15) (by omega) (by omega)
      exact ⟨h.1,h.2.trans (by omega)⟩
    exact ⟨⟨o,by omega⟩,le_rfl⟩

theorem unchanged (e : Primitive u) : core u=u := by
  have t:=e.2
  rw [core, dite_eq_right (by omega)]

theorem value (inv : Inv P) (u : ℕ) : P (6*core u+1) ↔ P (6*u+1) := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rw [core]
    split
    · apply (ih (16*(u/18)+15) (by omega)).trans
      have h:=PowerSixOrder.shift inv (u/18)
      rwa [show 18*(u/18)+17=u by omega] at h
    exact Iff.rfl

theorem choices (inv : Inv P) (h : First P m) : m%12=7 ∨ m%36=23 :=
  PowerUnitEdge.classes ⟨h.large,h.unit,h.clean inv⟩

theorem mode (inv : Inv P) (h : First P (early v)) (q : v%8=5) :
    head (middle v)%4=1 := by
  have o : v%2=1 := by omega
  by_contra n
  apply h.differs
  refine (earlier inv o).symm.trans ((left inv o n).trans (h.prior _ ?_ ?_ ?_))
  · unfold middle
    omega
  · unfold middle
    omega
  unfold early middle
  omega

#print axioms odd
#print axioms reduce
#print axioms right
#print axioms left
#print axioms earlier
#print axioms base
#print axioms unchanged
#print axioms value
#print axioms choices
#print axioms mode
end CollatzConjecture.PowerSixOrbit
