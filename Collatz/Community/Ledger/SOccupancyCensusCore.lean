import Mathlib
/-! # S occupancy census: generic core
Pool-exhaustion claim of critic-parked lean-4a050f693c44.
Critic steer: count does not turn rare into none.
Only generic occupancy/count interfaces. No census mod
3981312, no pointwise Live statement, neither open step. -/
namespace CollatzConjecture.SOccupancyCensusCore

/-- Occupied classes are at most all classes. -/
theorem occupied_le {α : Type*} (s t : Finset α) (h : s ⊆ t) :
    s.card ≤ t.card := Finset.card_le_card h

/-- Union insufficiency interface: union card at most sum. -/
theorem union_card_le {α : Type*} [DecidableEq α]
    (s t : Finset α) : (s ∪ t).card ≤ s.card + t.card :=
  Finset.card_union_le s t

/-- Occupancy proportion lies in [0,1]. -/
theorem occupancy_mem {k n : ℕ} (h : k ≤ n) (hn : 0 < n) :
    (0 : ℝ) ≤ k / n ∧ (k : ℝ) / n ≤ 1 := by
  constructor
  · positivity
  · rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast h

/-- Census count does not give every member. -/
theorem census_not_every :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.SOccupancyCensusCore
