import Collatz.Community.Ledger.PureSignedOffsetBudget
import Collatz.Community.Ledger.PureSignedOffsetEventuallyOdd

namespace CollatzConjecture.PureSignedOffsetCofinalBounds
open Function ScaledSignedPeriodicPump PureSignedOffsetShape
open PureSignedOffsetBudget PureSignedOffsetEventuallyOdd

theorem direct (δ d R : ℕ) (hd : 0 < d)
    (contact : ∀ n, ∃ A l r, n ≤ A ∧ d < 2^A ∧ 4 ≤ A+δ ∧ l ≤ R ∧ r ≤ R ∧
      shortcutStep^[l] (3^(A+δ-4)-1) = shortcutStep^[r] (shortcutStep^[A] (2^A-d))) :
    δ ≤ R+4 ∧ (∃ n, (step 1)^[n] (-(d:ℤ)) = -1) ∧ (d:ℤ) ≤ (2:ℤ)^(R+4-δ) := by
  have budgets (n : ℕ) : ∃ A, n ≤ A ∧ δ+evenClocks A (-(d:ℤ)) ≤ R+4 := by
    obtain ⟨A,l,r,hn,fit,large,hl,hr,equal⟩ := contact n
    exact ⟨A,hn,directBudget A d δ l r R hd fit large hl hr equal⟩
  obtain ⟨A,_,bound⟩ := budgets 0
  refine ⟨by omega, cofinalBudget d (R+4-δ) hd ?_⟩
  intro n
  obtain ⟨m,hm,limit⟩ := budgets n
  exact ⟨m,hm,by omega⟩

theorem crossed (δ d R : ℕ)
    (contact : ∀ n, ∃ A l r, n ≤ A ∧ d < 2^A ∧ 4 ≤ A+δ ∧ l ≤ R ∧ r ≤ R ∧
      shortcutStep^[l] (3^(A+δ-4)-1) = shortcutStep^[r] (shortcutStep^[A] (9*(2^A-d)-1))) :
    δ ≤ R+6 ∧ (∃ n, (step 1)^[n] (-((9*d+1:ℕ):ℤ)) = -1) ∧
      ((9*d+1:ℕ):ℤ) ≤ (2:ℤ)^(R+6-δ) := by
  have budgets (n : ℕ) : ∃ A, n ≤ A ∧ δ+evenClocks A (-((9*d+1:ℕ):ℤ)) ≤ R+6 := by
    obtain ⟨A,l,r,hn,fit,large,hl,hr,equal⟩ := contact n
    exact ⟨A,hn,crossedBudget A d δ l r R fit large hl hr equal⟩
  obtain ⟨A,_,bound⟩ := budgets 0
  refine ⟨by omega, cofinalBudget (9*d+1) (R+6-δ) (by omega) ?_⟩
  intro n
  obtain ⟨m,hm,limit⟩ := budgets n
  exact ⟨m,hm,by omega⟩

#print axioms direct
#print axioms crossed
end CollatzConjecture.PureSignedOffsetCofinalBounds
