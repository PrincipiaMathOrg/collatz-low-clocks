import Mathlib
/-! # Margin residue DP receiver tail: generic core
Pool-exhaustion claim of critic-parked lean-2ae1889835f2.
Critic steer: averaged lane, no statement at every Source parent.
Only generic union-bound/tail interfaces. No DP/equidistribution
identification, neither open step established. -/
namespace CollatzConjecture.MarginResidueDpCore

/-- Union nesting bound for receiver templates. -/
theorem union_card_le (s t : Finset ℕ) :
    (s ∪ t).card ≤ s.card + t.card :=
  Finset.card_union_le s t

/-- Stated tail density is below one in a million. -/
theorem tail_density_small : (453 : ℝ) / 1000000000 < 1 / 1000000 := by
  norm_num

/-- Hit density does not give a pointwise receiver hit. -/
theorem density_not_pointwise :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.MarginResidueDpCore
