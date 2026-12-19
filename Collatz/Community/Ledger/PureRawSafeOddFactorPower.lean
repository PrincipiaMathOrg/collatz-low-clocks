import Collatz.Community.Ledger.PureRawSafeOddGrowth

namespace CollatzConjecture.PureRawSafeOddFactorPower
open Function TriplingNineStackedThree PureRawInverseComposition
open PureRawSafeOddGrowth

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

-- The frozen normal-even row for grade 1131 modulo 3^9.
private def seed : Block := ⟨30,10,630743156,130030444,true⟩

private theorem seedValid : Valid seed := by
  constructor <;> decide +kernel

private theorem modularPower (n m target : ℕ) (h : Nat.powMod 2 n m=target%m) :
    Nat.ModEq m ((2:ℕ)^n) target := by
  simpa only [Nat.ModEq,Nat.powMod_def] using h

private theorem coarsePhase : Nat.ModEq (9*3^9)
    ((2:ℕ)^(812+PureRawCenteredGrowth.clock seed 0 38+66*1131))
    (PureRawCenteredGrowth.deficit seed 0 38) :=
  modularPower _ _ _ (by decide +kernel)

/-- Both parent arms are met at their starting values on this progression. -/
theorem atClass1131 :
    ∃ first < (3:ℕ)^120, ∀ v : ℕ, ∃ C : ℕ,
      let t := first+3^120*(47+v)
      let B := 2^(812+66*t)-12
      t%19683=1131 ∧ 0<C ∧ C%288=91 ∧ Zero81RankPurchases.Safe C ∧
        (2:ℕ)^32*C<B ∧ Paired 158 C B ∧
        ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
          (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
          (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  obtain ⟨first,small,all⟩ := payingProgression seed seedValid 0 38 47 9 1131 858993460
    (by decide) (by decide) coarsePhase (by decide +kernel) (by decide +kernel)
  have e : fullPower seed 0 (38+47)=120 := by decide
  have m : fullClock seed 0 (38+47)=158 := by decide
  rw [e] at small all
  refine ⟨first,small,fun v => ?_⟩
  obtain ⟨C,grade,row,safe,size,contact,paid⟩ := all v
  dsimp only at grade row safe size contact paid ⊢
  rw [m] at contact
  refine ⟨C,grade,by omega,row,safe,?_,contact,paid⟩
  exact (show (2:ℕ)^32*C≤(5*858993460)*C from
    Nat.mul_le_mul_right C (by decide)).trans_lt size

#print axioms atClass1131
end CollatzConjecture.PureRawSafeOddFactorPower
