import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Average participation bound does not imply a sup row bound

Abstract countermodel for part `lean-d4883b61305e`.

For every `N`, the row-weight function on `Fin (N + 1)` that is
`N` on row `0` and `0` on every other row has average
`N / (N + 1) < 1`, while its largest row weight is `N`, arbitrarily
large.  Hence an average participation-ratio bound, by itself,
implies no uniform sup bound on individual rows; uniformity must
come from extra structure.

Abstract countermodel only: it instantiates no Collatz kernel row,
buyer, or price, and discharges neither `noDivergentOrbit` nor
`noNontrivialCycle`.
-/

namespace CollatzConjecture.ParticipationAverageSupCountermodel

open Finset

/-- Single bad row: weight `N` on row `0`, zero elsewhere. -/
def badRow (N : ℕ) : Fin (N + 1) → ℚ :=
  fun i => if i = 0 then N else 0

theorem badRow_zero (N : ℕ) : badRow N 0 = N := by
  simp [badRow]

theorem badRow_nonneg (N : ℕ) (i : Fin (N + 1)) : 0 ≤ badRow N i := by
  unfold badRow
  split <;> positivity

theorem sum_badRow (N : ℕ) : ∑ i, badRow N i = N := by
  rw [Finset.sum_eq_single 0]
  · simp [badRow]
  · intro i _ hi
    simp [badRow, hi]
  · simp

/-- The average row weight is `< 1` for every `N`. -/
theorem average_badRow_lt_one (N : ℕ) :
    (∑ i, badRow N i) / (N + 1 : ℚ) < 1 := by
  rw [sum_badRow]
  rw [div_lt_one (by positivity : (0 : ℚ) < N + 1)]
  have h : (N : ℚ) < N + 1 := by linarith
  exact_mod_cast h

/-- Main countermodel: average `< 1` coexists with a row of
weight at least any prescribed bound `B`. -/
theorem average_bound_not_sup_bound (B : ℕ) :
    ∃ (N : ℕ) (f : Fin (N + 1) → ℚ),
      (∀ i, 0 ≤ f i) ∧
      (∑ i, f i) / (N + 1 : ℚ) < 1 ∧
      ∃ i, (B : ℚ) ≤ f i := by
  refine ⟨B, badRow B, badRow_nonneg B, average_badRow_lt_one B, 0, ?_⟩
  rw [badRow_zero]

end CollatzConjecture.ParticipationAverageSupCountermodel
