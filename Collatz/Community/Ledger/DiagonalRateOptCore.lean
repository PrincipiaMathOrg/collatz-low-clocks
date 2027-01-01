import Mathlib
/-! # Diagonal rate optimization: generic core
Pool-exhaustion claim of critic-parked lean-88d42c5b89e0.
Critic steer: averaged lane, no statement at every Source
parent. Only generic finite rate-optimization interfaces.
No R(a)/a-star identification, no max 1.965 for the actual
system, neither open step established. -/
namespace CollatzConjecture.DiagonalRateOptCore

/-- A finite rate family attains its maximum. -/
theorem exists_rate_max (s : Finset ℕ) (hs : s.Nonempty)
    (R : ℕ → ℝ) :
    ∃ a ∈ s, ∀ b ∈ s, R b ≤ R a := by
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image R hs
  exact ⟨a, ha, fun b hb => hmax b hb⟩

/-- Conditional optimum bound: if every rate is at most
1.965 then the maximum rate is too. -/
theorem rate_max_le {s : Finset ℕ} {R : ℕ → ℝ} {a : ℕ}
    (ha : a ∈ s) (h : ∀ b ∈ s, R b ≤ 1.965) :
    R a ≤ 1.965 := h a ha

/-- Diagonal rate is monotone in a pointwise bound. -/
theorem rate_mono {R S : ℕ → ℝ} (h : ∀ a, R a ≤ S a)
    {c : ℝ} (hS : ∀ a, S a ≤ c) (a : ℕ) : R a ≤ c :=
  le_trans (h a) (hS a)

/-- Average rate does not bound every diagonal. -/
theorem average_not_every :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by
  norm_num

end CollatzConjecture.DiagonalRateOptCore
