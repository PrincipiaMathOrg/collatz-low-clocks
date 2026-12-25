import Mathlib
/-! # Ballot injection transfer: generic core
Pool-exhaustion claim of critic-parked lean-68d54514f7f0.
Critic steer: density identity with no written chain to
Q(B) at an actual buyer; densities miss sparse sets.
Only generic injection/ratio interfaces. No oor/S or ray
identification, no liminf value, neither open step. -/
namespace CollatzConjecture.BallotInjectionCore

/-- Injection into ballot words bounds the source count. -/
theorem ballot_card_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hf : Set.InjOn f s) (hmaps : ∀ a ∈ s, f a ∈ t) :
    s.card ≤ t.card :=
  Finset.card_le_card_of_injOn f hmaps hf

/-- Ratio lower bound from a count lower bound. -/
theorem ratio_ge {a b c : ℝ} (hb : 0 < b)
    (h : c * b ≤ a) : c ≤ a / b := by
  rw [le_div_iff₀ hb]; linarith [h]

/-- Positive fraction at every scale is positive at a scale;
pointwise sparse conclusion is not implied. -/
theorem fraction_pos_at_scale (r : ℕ → ℝ) {c : ℝ}
    (hc : 0 < c) (h : ∀ k, c ≤ r k) (k : ℕ) : 0 < r k :=
  lt_of_lt_of_le hc (h k)

/-- Transfer of a lower bound through a comparison. -/
theorem transfer_ge {x y c : ℝ} (hxy : y ≤ x) (hy : c ≤ y) :
    c ≤ x := le_trans hy hxy

/-- Density does not reach a named sparse member:
explicit countermodel shape. -/
theorem density_not_pointwise :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by
  norm_num

end CollatzConjecture.BallotInjectionCore
