import Collatz.Ledger.PowerPairedLogStrict
import Collatz.Ledger.PowerPairedEcho

/-!
# Three simultaneous comparisons from the negative five periods

Every missing B produces a failed panel with the same odd part and
a binary budget at most 2^40 q. The budget includes all three phases.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}

def FivePanel (P : ℕ → Prop) (X : ℕ) :=
  P (9*X-10) ∧ P (9*X-7) ∧ P (9*X-5)

theorem ten_clock (f : Inv P) (p : 3≤X) : P (4*X-5) ↔ P (9*X-10) :=
  (turn f (x:=4*X-5) (y:=6*X-7) (by omega) (by omega)).trans
    (turn f (by omega) (by omega))

theorem seven_clock (f : Inv P) (p : 3≤X) : P (6*X-5) ↔ P (9*X-7) :=
  turn f (by omega) (by omega)

theorem five_clock (f : Inv P) (o : X%2=1) : P (3*X-2) ↔ P (9*X-5) :=
  (turn f (x:=3*X-2) (y:=(9*X-5)/2) (by omega) (by omega)).trans
    (half f (by omega)).symm

theorem five_panel (f : Inv P) (o : X%2=1) (p : 3≤X) :
    FivePanel P X ↔ P (4*(X-1)-1) ∧ P (6*(X-1)+1) ∧ P (3*(X-1)+1) := by
  rw [FivePanel,← ten_clock f p,← seven_clock f p,← five_clock f o,
    show 4*(X-1)-1=4*X-5 by omega,show 6*(X-1)+1=6*X-5 by omega,
    show 3*(X-1)+1=3*X-2 by omega]

theorem five_period (f : Inv P) (p : 0<r) (j : ℕ) :
    P (B (2^(3*j)*r)) ↔ P (9*(3^(40+2*j)*r)-5) := by
  have e := shortcut_signedFive_periods_of_positive (by omega : 0<21+j) p
  have a : B (2^(3*j)*r) = 2^(3*(21+j))*r-5 := by
    unfold B
    rw [← mul_assoc,← pow_add,show 63+3*j=3*(21+j) by omega]
  have b : 3^(2*(21+j))*r=9*(3^(40+2*j)*r) := by
    rw [show 2*(21+j)=2+(40+2*j) by omega,pow_add,mul_assoc]
    rfl
  rw [a,iterate f (3*(21+j)) _,e,b]

/-- Each residual phase uses at most its original budget. -/
theorem panel_of_bad (f : Inv P) (p : 0<r) (bad : ¬P (B (2^e*r))) :
    ∃ n, 40≤n ∧ n≤40+e ∧ 3*n≤122+2*e ∧ ¬FivePanel P (3^n*r) := by
  obtain ⟨j,rfl|rfl|rfl⟩ : ∃ j, e=3*j ∨ e=3*j+1 ∨ e=3*j+2 := ⟨e/3,by omega⟩
  · exact ⟨40+2*j,by omega,by omega,by omega,fun h => bad ((five_period f p j).mpr h.2.2)⟩
  · rw [pow_succ,mul_assoc] at bad
    refine ⟨40+2*j+1,by omega,by omega,by omega,fun h => bad
      ((five_period f (by omega : 0<2*r) j).mpr ?_)⟩
    have a : 0<3^(40+2*j)*r := by positivity
    rw [mul_left_comm (3^(40+2*j))]
    have u := h.2.1
    rw [pow_succ',mul_assoc] at u
    exact (turn f (by omega) (by omega)).mpr u
  rw [pow_add,mul_assoc] at bad
  refine ⟨40+2*j+2,by omega,by omega,by omega,fun h => bad
    ((five_period f (by positivity : 0<2^2*r) j).mpr ?_)⟩
  have u := h.1
  rw [pow_add,mul_right_comm (3^(40+2*j))] at u
  have a : 0<3^(40+2*j)*r := by positivity
  rw [mul_left_comm (3^(40+2*j))]
  have c := (ten_clock f (X:=9*(3^(40+2*j)*r)) (by omega)).mpr (by convert u using 2; ring)
  convert c using 2; ring

theorem pay_small_panel (d : U s) (p : 0<r) (hi : 1≤n)
    (small : n≤23) (b : 2^40*r ≤ s.m) : FivePanel s.P (3^n*r) := by
  have lo : 3≤3^n*r := (show 3≤3^n by
    simpa using Nat.pow_le_pow_right (by decide : 0<3) hi).trans
      (Nat.le_mul_of_pos_right _ p)
  have up := Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0<3) small)
  exact ⟨d.frame.first.earlier _ (by omega) (by omega),d.frame.first.earlier _ (by omega) (by omega),
    d.frame.first.earlier _ (by omega) (by omega)⟩

#print axioms ten_clock
#print axioms seven_clock
#print axioms five_clock
#print axioms five_panel
#print axioms five_period
#print axioms panel_of_bad
#print axioms pay_small_panel
end CollatzConjecture.PowerPairedPropagation
