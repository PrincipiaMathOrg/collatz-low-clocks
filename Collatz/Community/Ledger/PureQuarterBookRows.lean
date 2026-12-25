import Collatz.Community.Ledger.PureGradeBookAffordability

namespace CollatzConjecture.PureQuarterBookRows
open Zero81HeightThreeCells (Cell B C)
open PureGradeBookAffordability (BookRow)
open PureGradePayment (Removed)

def direct : Cell :=
  ⟨464261,531441,65953819,75497472,23,6,21,4,false,108831,531441⟩

def crossed : Cell :=
  ⟨384596264,387420489,9593229979,9663676416,28,4,29,5,true,227185530,387420489⟩

theorem direct_checked : PureGradeReversal.good direct = true := by decide +kernel
theorem crossed_checked : PureGradeReversal.good crossed = true := by decide +kernel

theorem direct_quarter (n : ℕ) : C direct n < B direct n/4 := by
  change 65953819+75497472*n < (267414580+306110016*n)/4
  omega

theorem crossed_quarter (n : ℕ) : C crossed n < B crossed n/4 := by
  change 9593229979+9663676416*n < (221527448308+223154201664*n)/4
  omega

theorem crossed_twenty_three (n : ℕ) : 23*C crossed n < B crossed n := by
  change 23*(9593229979+9663676416*n) < 221527448308+223154201664*n
  omega

def PureQuarterPaid (w : Cell) (u : ℕ) : Prop :=
  let b := (2:ℕ)^(812+66*(w.first+w.period*u))-12
  ∃ n, b = B w n ∧ C w n < b/4 ∧ BookRow b ∧ Removed b ∧
    ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
      (TriplingAgreementBelowWith EvenCoverActualParent.W P b →
        (P b ↔ P (9*b-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P b →
        (P b ↔ P (9*b-1)))

private theorem transfer (w : Cell) (u : ℕ) (ok : PureGradeReversal.good w=true)
    (clear : w.c%9216≠1819) (stride : w.dc%9216=0)
    (quarter : ∀ n, C w n<B w n/4) : PureQuarterPaid w u := by
  obtain ⟨n,hn⟩ := PureGradeReversal.power ok u
  have e : (2:ℕ)^(812+66*(w.first+w.period*u))-12=B w n := by omega
  unfold PureQuarterPaid
  dsimp only
  rw [e]
  refine ⟨n,rfl,quarter n,⟨w,n,ok,clear,stride,rfl⟩,
    PureGradeBookAffordability.removed_of_book_row ok clear stride n,?_⟩
  intro P inv
  exact ⟨PureGradePayment.original ok inv n,
    PureGradeBookAffordability.pay_book_row ok clear stride n inv⟩

theorem direct_pure (u : ℕ) : PureQuarterPaid direct u :=
  transfer direct u direct_checked (by decide) (by decide) direct_quarter

theorem crossed_pure (u : ℕ) : PureQuarterPaid crossed u :=
  transfer crossed u crossed_checked (by decide) (by decide) crossed_quarter

#print axioms direct_pure
#print axioms crossed_pure
#print axioms crossed_twenty_three
end CollatzConjecture.PureQuarterBookRows
