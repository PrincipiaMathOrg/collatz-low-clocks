import Collatz.Community.Ledger.PureRawSafeOddGrowth

namespace CollatzConjecture.PureRawSafeOddFactorPowerFrontier
open Function TriplingNineStackedThree PureRawInverseComposition
open PureRawSafeOddGrowth

set_option maxRecDepth 20000
set_option maxHeartbeats 22000000

private def seed : Fin 3 → Block := ![
  ⟨35,13,23433114356,8823416036,true⟩,
  ⟨30,10,787360052,197268652,false⟩,
  ⟨29,9,446555956,89689316,false⟩
]
private def mode : Fin 3 → Fin 5 := ![4,0,0]
private def initial : Fin 3 → ℕ := ![35,38,39]
def gradeClass : Fin 3 → ℕ := ![2807,16392,18478]

private theorem seedValid (i : Fin 3) : Valid (seed i) := by
  fin_cases i <;> constructor <;> decide +kernel

private theorem modularPower (n m target : ℕ) (h : Nat.powMod 2 n m=target%m) :
    Nat.ModEq m ((2:ℕ)^n) target := by
  simpa only [Nat.ModEq,Nat.powMod_def] using h

private theorem coarsePhase (i : Fin 3) : Nat.ModEq (9*3^9)
    ((2:ℕ)^(812+PureRawCenteredGrowth.clock (seed i) (mode i) (initial i)+66*gradeClass i))
    (PureRawCenteredGrowth.deficit (seed i) (mode i) (initial i)) :=
  modularPower _ _ _ (by fin_cases i <;> decide +kernel)

/-- The other three last residue classes have the same clock-158 construction. -/
theorem atOtherClasses (i : Fin 3) :
    ∃ first < (3:ℕ)^120, ∀ v : ℕ, ∃ C : ℕ,
      let t := first+3^120*(47+v)
      let B := 2^(812+66*t)-12
      t%19683=gradeClass i ∧ 0<C ∧ C%288=91 ∧ Zero81RankPurchases.Safe C ∧
        (2:ℕ)^32*C<B ∧ Paired 158 C B ∧
        ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
          (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
          (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  have classBound : gradeClass i<19683 := by fin_cases i <;> decide
  obtain ⟨first,small,all⟩ := payingProgression (seed i) (seedValid i) (mode i) (initial i) 47
    9 (gradeClass i) 858993460 (by decide) (by fin_cases i <;> decide) (coarsePhase i)
    (by fin_cases i <;> decide +kernel) (by fin_cases i <;> decide +kernel)
  have e : fullPower (seed i) (mode i) (initial i+47)=120 := by fin_cases i <;> decide
  have m : fullClock (seed i) (mode i) (initial i+47)=158 := by fin_cases i <;> decide
  rw [e] at small all
  refine ⟨first,small,fun v => ?_⟩
  obtain ⟨C,grade,row,safe,size,contact,paid⟩ := all v
  dsimp only at grade row safe size contact paid ⊢
  rw [show (3:ℕ)^9=19683 by decide,Nat.mod_eq_of_lt classBound] at grade
  rw [m] at contact
  refine ⟨C,grade,by omega,row,safe,?_,contact,paid⟩
  exact (show (2:ℕ)^32*C≤(5*858993460)*C from
    Nat.mul_le_mul_right C (by decide)).trans_lt size

#print axioms atOtherClasses
end CollatzConjecture.PureRawSafeOddFactorPowerFrontier
