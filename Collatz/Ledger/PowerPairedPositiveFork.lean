import Collatz.Ledger.PowerPairedFullPrice

/-!
# From a failed pure column to a rejected multiple or a signed neighbour

Put A=4t+1 and X=3A.  The troublesome residue X=11 mod 16 is
handled by the full, unbounded fork at v=(X+5)/16.  No table of
binary lifts of v is required.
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


theorem pure_seven (i : Inv P) (a : X%8=7) : P (X-1) ↔ P (3*X) := by
  apply (half i (n:=(X-1)/2) (by omega)).trans
  apply (turn i (y:=(3*X-1)/4) (by omega) (by omega)).trans
  apply (turn i (y:=(9*X+1)/8) (by omega) (by omega)).trans
  symm
  apply (turn i (y:=2*(2*((9*X+1)/8))) (by omega) (by omega)).trans
  exact (halves i _).trans (halves i _)

theorem pure_three (i : Inv P) (a : X%16=3) : P (X-1) ↔ P X := by
  apply (half i (n:=(X-1)/2) (by omega)).trans
  apply (turn i (y:=2*((3*X-1)/8)) (by omega) (by omega)).trans
  exact (halves i _).trans (unit_three i a).symm

theorem pure_eleven (i : Inv P) (e : 3*a+5=16*v) (p : 0<v) :
    (P (3*a-1) ↔ P (a-5)) ∨ (P (3*a-1) ↔ P a) := by
  have l : P (a-5) ↔ P (v-1) := by
    apply (half i (n:=2*((a-5)/4)) (by omega)).trans
    apply (halves i _).trans
    apply (turn i (y:=2*(v-1)) (by omega) (by omega)).trans
    exact halves i _
  have r : P a ↔ P (4*v-1) := by
    apply (turn i (y:=2*(4*v-1)) (by omega) (by omega)).trans
    exact halves i _
  have m : P (3*a-1) ↔ P (2*v-1) := by
    apply (half i (n:=8*v-3) (by omega)).trans
    apply (turn i (y:=2*(2*(3*v-1))) (by omega) (by omega)).trans
    exact (halves i _).trans ((halves i _).trans (PowerSixTriple.lift i p).symm)
  have h:=PowerSixTriple.descend i v p 1 (by decide)
  rw [one_mul] at h
  rcases h with h|h
  · exact .inl (m.trans (h.trans l.symm))
  exact .inr (m.trans (h.trans r.symm))

theorem pure_fork (i : Inv P) (a : X%4=1) (p : ¬P (3*X-1)) :
    (X%8=5 ∧ ¬P (9*X)) ∨ (X%16=1 ∧ ¬P (3*X)) ∨
    (X%16=9 ∧ (¬P (X-5) ∨ ¬P X)) := by
  rcases (show X%8=5 ∨ X%16=1 ∨ X%16=9 by omega) with v|v|v
  · refine .inl ⟨v,?_⟩
    have h:=pure_seven i (X:=3*X) (by omega)
    rw [show 3*(3*X)=9*X by omega] at h
    exact fun b => p (h.mpr b)
  · exact .inr (.inl ⟨v,fun b => p ((pure_three i (by omega)).mpr b)⟩)
  refine .inr (.inr ⟨v,?_⟩)
  rcases pure_eleven i (a:=X) (v:=(3*X+5)/16) (by omega) (by omega) with b|b
  · exact .inl (fun z => p (b.mpr z))
  exact .inr (fun z => p (b.mpr z))

theorem loss_fork (i : Inv P) (p : ¬P (6*t+1)) :
    (t%2=1 ∧ ¬P (9*(4*t+1))) ∨ (t%4=0 ∧ ¬P (3*(4*t+1))) ∨
    (t%4=2 ∧ (¬P (t-1) ∨ ¬P (4*t+1))) := by
  have u : ¬P (3*(4*t+1)-1) := by
    rw [show 3*(4*t+1)-1=2*(6*t+1) by omega,halves i]
    exact p
  rcases pure_fork i (by omega) u with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨by omega,b⟩
  · exact .inr (.inl ⟨by omega,b⟩)
  rw [show 4*t+1-5=2*(2*(t-1)) by omega,halves i,halves i] at b
  exact .inr (.inr ⟨by omega,b⟩)

theorem paid_pure (i : Inv P) (a : X%4=1) (p : P (X-5))
    (b : P X) (c : P (3*X)) (d : P (9*X)) : P (3*X-1) := by
  by_contra no
  rcases pure_fork i a no with ⟨_,h⟩|⟨_,h⟩|⟨_,h|h⟩
  · exact h d
  · exact h c
  · exact h p
  exact h b

#print axioms pure_seven
#print axioms pure_three
#print axioms pure_eleven
#print axioms pure_fork
#print axioms loss_fork
#print axioms paid_pure
end CollatzConjecture.PowerPairedPropagation
