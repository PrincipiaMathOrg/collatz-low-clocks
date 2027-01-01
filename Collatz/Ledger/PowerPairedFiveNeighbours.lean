import Collatz.Ledger.PowerPairedFiveFirst

/-!
# The two lower neighbours at the first negative-five failure

Write X=9Y. The three comparisons are made at consecutive iterates of
6Y-1. Order the targets by 4X, 6X, 9X, so that both smaller offsets
are paid at the first failure.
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

structure FiveRow (P : ℕ → Prop) (X : ℕ) : Prop where
  odd : X%2=1
  div : 9 ∣ X
  size : 27≤X
  back : P (4*(X/9)-1)
  initial : P (2*(X/3)-1)
  base : P (X-1)
  adjacent : P (X-2)
  earlier : FivePanel P (X/3)
  bad : ¬FivePanel P X

theorem FiveFirst.supply (f : FiveFirst s r n) (d : U s) : FiveRow s.P (3^n*r) := by
  have o:=f.odd
  have p : 0<r := by omega
  have a:=f.floor
  obtain ⟨i,rfl⟩ : ∃ i, n=i+2 := ⟨n-2,by omega⟩
  have b:=f.money
  have low : 3≤3^i*r := (show 3≤3^i by
    simpa using Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1 ≤ i)).trans
      (Nat.le_mul_of_pos_right _ p)
  have hl : 3^(i+2)*r=9*(3^i*r) := by ring
  have hu : 3^(i+2)*r=3*(3^(i+1)*r) := by ring
  have h₁ : 3^(i+2)*r/3=3^(i+1)*r := by omega
  have h₂ : 3^(i+2)*r/9=3^i*r := by omega
  have prev:=f.before (i+1) (by omega) (by omega)
  refine ⟨odd_three o _,⟨_,hl⟩,by omega,?_,?_,d.minus p (by omega) b,?_,by rwa [h₁],f.bad⟩
  · rw [h₂,mul_left_comm]
    exact d.minus (by omega) (by omega)
      (by rw [show 2^i*(4*r)=2^(i+2)*r by ring];exact b)
  · rw [h₁,mul_left_comm]
    exact d.minus (by omega) (by omega)
      (by rw [show 2^(i+1)*(2*r)=2^(i+2)*r by ring];exact b)
  have t:=odd_three o (i+1)
  rw [hu]
  exact (five_clock d.frame.inv t).mpr prev.2.2

theorem FiveRow.steps (f : FiveRow P X) :
    shortcutStep (2*(X/3)-1)=X-1 ∧ shortcutStep (X-1)=(X-1)/2 := by
  have e := f.div
  have o := f.odd
  have p := f.size
  unfold shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem FiveRow.losses (f : FiveRow P X) (i : Inv P) :
    Loss P (2*(X/3)-1) ∨ Loss P (X-1) ∨ Loss P ((X-1)/2) := by
  have e := f.div
  have o := f.odd
  have p := f.size
  have h := f.bad
  rw [five_panel i o (by omega)] at h
  by_cases a : P (4*(X-1)-1)
  · by_cases b : P (6*(X-1)+1)
    · refine .inr (.inr ⟨by omega,?_,?_⟩)
      · rw [← f.steps.2]
        exact (i _).mp f.base
      rw [show 6*((X-1)/2)+1=3*(X-1)+1 by omega]
      exact fun c => h ⟨a,b,c⟩
    exact .inr (.inl ⟨by omega,f.base,b⟩)
  exact .inl ⟨by omega,f.initial,by rw [show 6*(2*(X/3)-1)+1=4*(X-1)-1 by omega];exact a⟩

structure FiveNeighbours (P : ℕ → Prop) (M : ℕ) : Prop where
  div : 9 ∣ M
  size : 99≤M
  low : P (M/9-1)
  ten : P (M-10)
  seven : P (M-7)
  bad : ¬P (M-5)

theorem FiveRow.neighbours (f : FiveRow P X) (i : Inv P) :
    ∃ M, (M=4*X ∨ M=6*X ∨ M=9*X) ∧ FiveNeighbours P M := by
  have e := f.div
  have o := f.odd
  have p := f.size
  have t : P (3*X-5) := by rw [show 3*X-5=9*(X/3)-5 by omega];exact f.earlier.2.2
  by_cases a : P (4*X-5)
  · have pa := (ten_clock i (by omega : 3≤X)).mp a
    by_cases b : P (6*X-5)
    · have pb := (seven_clock i (by omega : 3≤X)).mp b
      exact ⟨9*X,.inr (.inr rfl),⟨by omega,by omega,by rw [show 9*X/9=X by omega];exact f.base,
        pa,pb,fun c => f.bad ⟨pa,pb,c⟩⟩⟩
    refine ⟨6*X,.inr (.inl rfl),⟨by omega,by omega,?_,?_,?_,b⟩⟩
    · rw [show 6*X/9=2*(X/3) by omega]
      exact f.initial
    · exact (half i (by omega)).mpr t
    exact (turn i (by omega) (by omega)).mpr pa
  refine ⟨4*X,.inl rfl,⟨by omega,by omega,?_,?_,?_,a⟩⟩
  · rw [show 4*X/9=4*(X/9) by omega]
    exact f.back
  · apply (half i (n:=2*X-5) (by omega)).mpr
    exact (turn i (by omega) (by omega)).mpr f.earlier.2.1
  apply (turn i (y:=6*X-10) (by omega) (by omega)).mpr
  exact (half i (by omega)).mpr t

theorem FiveNeighbours.loss (f : FiveNeighbours s.P M) :
    Loss s.P (shortcutStep (M/9-1)) := by
  have a:=f.div
  have b:=f.size
  refine high_loss (by omega) f.low ?_
  rw [show 9*(M/9-1)+4=M-5 by omega]
  exact f.bad

theorem FiveNeighbours.residue (f : FiveNeighbours P M) (i : Inv P) :
    M%16≠15 ∧ (M%16=1 → ¬P (2*M-5)) := by
  have b:=f.size
  refine ⟨?_,fun c g => f.bad (PowerPairedEcho.neighbours i c (by omega) f.seven g)⟩
  intro c
  let x := (M-7)/8
  have a : M=8*x+7 ∧ x%2=1 := by unfold x;omega
  have h : P x := by
    have p:=f.seven
    rw [show M-7=2*(2*(2*x)) by omega,halves i,halves i,halves i] at p
    exact p
  apply f.bad
  apply (half i (n:=4*x+1) (by omega)).mpr
  apply (turn i (y:=6*x+2) (by omega) (by omega)).mpr
  apply (half i (n:=3*x+1) (by omega)).mpr
  apply (half i (n:=(3*x+1)/2) (by omega)).mpr
  exact (turn i (by omega) (by omega)).mp h

#print axioms FiveFirst.supply
#print axioms FiveRow.steps
#print axioms FiveRow.losses
#print axioms FiveRow.neighbours
#print axioms FiveNeighbours.loss
#print axioms FiveNeighbours.residue
end CollatzConjecture.PowerPairedPropagation
