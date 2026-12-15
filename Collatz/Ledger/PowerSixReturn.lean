import Collatz.Ledger.PowerSixJoint

/-!
# Inverting the short exit and composing it with the earlier shifts

Every target at y = 2 mod 9 has a smaller antecedent prime to 3.
For an ordinary first failure the antecedent must be the exceptional
unit. Composing the exit with one shift lowers the original starting
index. At two shifts it lowers the exit instead.
-/
namespace CollatzConjecture.PowerSixReturn
open PowerPairTransfer (Inv)
open PowerSixOrbit (middle head right earlier early core value)
open PowerSixTariff (price label)
open PowerSixOrder (Below shift)
open PowerSixShort (turn)
open PowerSixExit (cross out)
open PowerSixFunds (ones)
open PowerBoundaryQuartet (halves)
open Row314UnitCore (First)
set_option maxRecDepth 70000
set_option maxHeartbeats 100000000

variable {P : ℕ → Prop} {y t w v u : ℕ}

def back (y : ℕ) := (16*y+1)/3
def high (y : ℕ) := (32*y-1)/27

theorem return_three (inv : Inv P) (r : y%3=2) :
    P (back y) ↔ P (6*y+1) := by
  have a:=turn inv (x:=back y) (y:=8*y+1) (by unfold back;omega)
    (by unfold back;omega)
  have b:=turn inv (x:=8*y+1) (y:=2*(6*y+1)) (by omega) (by omega)
  exact a.trans (b.trans (halves inv _))

theorem full (inv : Inv P) (f : First P (6*y+1)) : y%9≠2 := by
  intro r
  have a:=return_three inv (y:=y) (by omega)
  exact f.differs (a.symm.trans (f.prior _ (by unfold back;omega)
    (by unfold back;omega) (by unfold back;omega)))

theorem only (inv : Inv P) (one : P 1) (l : Below P y) (n : ¬P (6*y+1))
    (o : y%2=1) (r : y%9=2) : y%54=11 := by
  by_contra! h
  apply n
  apply (return_three inv (by omega)).mp
  apply PowerSixFunds.unit inv one l <;> unfold back <;> omega

theorem left (inv : Inv P) (one : P 1) (l : Below P y) (n : ¬P (6*y+1))
    (o : y%2=1) (h : head (middle y)%4=1) : y%16=5 := by
  have w:=(right inv o h).symm.trans (earlier inv o)
  have e : y%8=5 := by
    by_contra! z
    apply n
    apply w.mpr
    apply PowerSixFunds.unit inv one l <;> unfold early <;> omega
  by_contra! z
  exact n (PowerSixExit.paid inv one l (PowerSixExit.orient (by omega) h))

theorem nine (inv : Inv P) (one : P 1) (l : Below P y) (n : ¬P (6*y+1)) :
    y%16≠9 := by
  intro e
  have h : head (middle y)%4=1 := by
    rw [head,dite_eq_left (by unfold middle;omega),
      head,dite_eq_right (by unfold middle;omega)]
    unfold middle
    omega
  have:=left inv one l n (by omega) h
  omega

theorem edge (inv : Inv P) (r : y%54=11) :
    (high y)%64=13 ∧ out (high y)=y ∧ back y=early (high y) ∧
    (P (6*core (high y)+1) ↔ P (6*y+1)) := by
  have a : high y%64=13 := by unfold high;omega
  have b : out (high y)=y := by unfold out high;omega
  have z:=(value inv (high y)).trans (cross inv (by omega))
  rw [b] at z
  exact ⟨a,b,by unfold back early high;omega,z⟩

theorem descend (inv : Inv P) (one : P 1) (l : Below P y) (n : ¬P (6*y+1))
    (r : y%54=11) : y < core (high y) := by
  have a:=edge inv r
  have b : y ≤ core (high y) := by
    by_contra! z
    exact n (a.2.2.2.mp (ones inv one l (by omega) (by omega)))
  have e : core (high y)≠y := by
    intro g
    have w:=PowerSixQuote.positions g (by have:=a.1;omega) (by unfold high;omega)
    unfold high at w
    omega
  omega

theorem push_one (inv : Inv P) (r : w%256=239) :
    P (6*w+1) ↔ P (6*(227+243*(w/256))+1) := by
  obtain ⟨t,rfl⟩ : ∃ t, w=239+256*t := ⟨w/256,by omega⟩
  have g:=shift inv (14+16*t)
  rw [show 16*(14+16*t)+15=239+256*t by omega,
    show 18*(14+16*t)+17=269+288*t by omega] at g
  have z:=g.trans (cross inv (by omega))
  rwa [show out (269+288*t)=227+243*((239+256*t)/256) by unfold out;omega] at z

theorem pay_one (inv : Inv P) (one : P 1) (l : Below P w) (r : w%256=239) :
    P (6*w+1) :=
  (push_one inv r).mpr (ones inv one l (by omega) (by omega))

theorem push_two (inv : Inv P) (r : y%4374=3143) :
    P (6*y+1) ↔ P (6*(2943+4096*(y/4374))+1) := by
  obtain ⟨t,rfl⟩ : ∃ t, y=3143+4374*t := ⟨y/4374,by omega⟩
  have g:=shift inv (183+256*t)
  have h:=shift inv (206+288*t)
  rw [show 16*(183+256*t)+15=2943+4096*t by omega,
    show 18*(183+256*t)+17=3311+4608*t by omega] at g
  rw [show 16*(206+288*t)+15=3311+4608*t by omega,
    show 18*(206+288*t)+17=3725+5184*t by omega] at h
  have z:=(g.trans h).trans (cross inv (by omega))
  rw [show out (3725+5184*t)=3143+4374*t by unfold out;omega] at z
  rw [show (3143+4374*t)/4374=t by omega]
  exact z.symm

theorem pay_two (inv : Inv P) (one : P 1) (l : Below P y) (r : y%4374=3143) :
    P (6*y+1) :=
  (push_two inv r).mpr (ones inv one l (by omega) (by omega))

#print axioms return_three
#print axioms full
#print axioms only
#print axioms left
#print axioms nine
#print axioms edge
#print axioms descend
#print axioms push_one
#print axioms pay_one
#print axioms push_two
#print axioms pay_two
end CollatzConjecture.PowerSixReturn
