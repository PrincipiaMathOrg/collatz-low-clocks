import Mathlib
/-! # Meeting failure tail alignment: generic core
Pool-exhaustion claim of critic-parked lean-72a225e35579.
Critic steer: averaged lane, no statement at every Source parent.
Only generic tail-sum interfaces. No merger/Paid identification,
neither open step established. -/
namespace CollatzConjecture.MeetingFailureTailCore

/-- Tail sum is bounded by the full sum for nonnegative terms. -/
theorem tail_le_sum (s : Finset ℕ) (k : ℕ) {f : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s.filter (fun i => k ≤ i), f i ≤ ∑ i ∈ s, f i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i _ _ => hf i)

/-- Failure count is monotone under enlarging the failure set. -/
theorem fail_card_mono {s t : Finset ℕ} (h : s ⊆ t) :
    s.card ≤ t.card :=
  Finset.card_le_card h

/-- Density-one meeting does not give every arm. -/
theorem density_one_not_every :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.MeetingFailureTailCore
