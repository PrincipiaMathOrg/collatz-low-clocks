import Collatz.Ledger.PowerPairedFirstExit

/-!
# The odd last member of a negative-five panel

Reuse the signed departure theorems at the actual labels.
A physical smaller-visitor budget at the first omission is not assumed.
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


open private shortExit_singleOdd_afterTwoHalvings from
  Collatz.Ledger.SignedFiveThreeHalving
open PowerPairedEcho (transport neighbours)

structure OddPanel (P : ℕ → Prop) (X : ℕ) : Prop where
  odd : X%2=1
  div : 9 ∣ X
  size : 27≤X
  base : P (X-1)
  oldFive : P (X-5)
  oldSeven : P (X-7)
  third : P (3*X-5)
  seven : P (9*X-7)
  bad : ¬P (9*X-5)

theorem OddPanel.not_five (g : OddPanel P X) (i : Inv P) (p : P (9*X-1)) :
    (9*X)%16≠5 := by
  intro a
  have b:=g.size
  rcases show (9*X)%32=5 ∨ (9*X)%32=21 by omega with z|z
  · obtain ⟨l,r⟩:=signedFive_deepEvenExit_replay (X/32)
    rw [show 32*(8+9*(X/32))=9*X-5 by omega] at l
    rw [show 24+32*(X/32)=X-5 by omega] at r
    exact g.bad (transport i (l.trans r.symm) g.oldFive)
  obtain ⟨l,_,r,_⟩:=shortcut_signedExit_oddRelocation 2 (9*X/32)
  rw [show 2^(2+2)*(2*(9*X/32)+1)=9*X-5 by omega] at l r
  rw [show 9*X-5+2^2=9*X-1 by omega] at r
  exact g.bad (transport i (l.trans r.symm) p)

theorem OddPanel.not_thirteen (g : OddPanel P X) (i : Inv P) (p : P (9*X-1)) :
    (9*X)%16≠13 := by
  intro a
  obtain ⟨j,l|r⟩:=signedFive_threeHalving_checkpoints a (by omega)
  · exact g.bad (transport i l p)
  rw [show 9*X/3=3*X by omega] at r
  exact g.bad (transport i r g.third)

theorem OddPanel.not_nine (g : OddPanel P X) (i : Inv P) (p : P (9*X-1))
    (b : P (27*X-1)) : (9*X)%16≠9 := by
  intro a
  have e : Exit (27*X) := ⟨0,27*X,by simp,by omega⟩
  have l:=(e.free i).mpr b
  have v:=g.size
  have y : P (9*(9*X)-1) :=
    (turn i (x:=2*(27*X)-1) (by omega) (by omega)).mp l
  exact g.bad (shortExit_singleOdd_afterTwoHalvings i a ⟨_,rfl⟩ p
    (by rw [show 3*(9*X)=27*X by omega];exact b) y g.seven
    (by rw [show 9*X/9=X by omega];exact g.oldFive)
    (by rw [show 9*X/9=X by omega];exact g.oldSeven))

theorem OddPanel.shape (g : OddPanel P X) (i : Inv P) (p : P (9*X-1))
    (b : P (27*X-1)) :
    X%4=3 ∨ (X%16=9 ∧ ¬P (2*(9*X)-5)) := by
  have o:=g.odd
  have z:=g.size
  have a:=g.not_five i p
  have c:=g.not_thirteen i p
  have d:=g.not_nine i p b
  by_cases h : X%4=3
  · exact .inl h
  exact .inr ⟨by omega,fun e => g.bad (neighbours i (by omega) (by omega) g.seven e)⟩

theorem OddPanel.first (g : OddPanel P X) (i : Inv P) (a : X=2*v+1) (o : v%2=1) :
    Missing P v := by
  have p:=g.base
  rw [show X-1=2*v by omega,halves i] at p
  have b:=g.bad
  rw [← five_clock i g.odd,show 3*X-2=6*v+1 by omega] at b
  have l:=g.seven
  rw [← seven_clock i (by have := g.size;omega : 3≤X),
    show 6*X-5=1+4^1*(3*v) by omega,PowerRayUniversal.transport i,
    show 1+3^1*(3*v)=1+3*(3*v) by omega,
    ← PowerRayTernary.oddStep i (by omega : 3*v%2=1)] at l
  exact ⟨o,p,b,l⟩

theorem OddPanel.third_fold (g : OddPanel P X) (i : Inv P) (a : X=8*v+1)
    (o : v%2=1) (p : P (9*X-1)) : Missing P (3*v) := by
  have b:=g.bad
  rw [← five_clock i g.odd,show 3*X-2=1+4^1*(6*v) by omega,PowerRayUniversal.transport i,
    show 1+3^1*(6*v)=6*(3*v)+1 by omega] at b
  have l:=g.seven
  rw [← seven_clock i (by have := g.size;omega : 3≤X),
    show 6*X-5=1+4^2*(3*v) by omega,PowerRayUniversal.transport i,
    show 1+3^2*(3*v)=1+3*(3*(3*v)) by omega,
    ← PowerRayTernary.oddStep i (by omega : 3*(3*v)%2=1)] at l
  rw [show 9*X-1=2^3*(1+3*(3*v)) by omega,zero_line i,
    ← PowerRayTernary.oddStep i (by omega : 3*v%2=1)] at p
  exact ⟨by omega,p,b,l⟩

#print axioms OddPanel.not_five
#print axioms OddPanel.not_thirteen
#print axioms OddPanel.not_nine
#print axioms OddPanel.shape
#print axioms OddPanel.first
#print axioms OddPanel.third_fold
end CollatzConjecture.PowerPairedPropagation
