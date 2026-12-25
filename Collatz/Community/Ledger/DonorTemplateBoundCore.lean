import Mathlib
/-! # Donor templates hitting Fits: generic core
Pool-exhaustion claim of critic-parked lean-9b436df8f306.
Critic steer: count/tail statement, no density reaches
every member of a sparse set. Only generic injection and
subset counting bounds. No Fits/X-donor identification,
no contact-clock estimate, neither open step established. -/
namespace CollatzConjecture.DonorTemplateBoundCore

/-- Templates injecting into a finite target are bounded by it. -/
theorem template_card_le_of_inj {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hf : Set.InjOn f s) (hmaps : ∀ a ∈ s, f a ∈ t) :
    s.card ≤ t.card :=
  Finset.card_le_card_of_injOn f hmaps hf

/-- Hitting templates are a sub-count of all templates. -/
theorem hitting_card_le (s : Finset ℕ) (p : ℕ → Prop)
    [DecidablePred p] :
    (s.filter p).card ≤ s.card :=
  Finset.card_filter_le s p

/-- Depth beyond N is a sub-count at any fixed depth cap. -/
theorem deep_templates_le (s : Finset ℕ) (N : ℕ) :
    (s.filter (fun m => N < m)).card ≤ s.card :=
  Finset.card_filter_le s _

/-- Contact clock arithmetic: p = E + m + V + 1 is monotone
in depth m. -/
theorem contact_clock_mono {E V m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    E + m₁ + V + 1 ≤ E + m₂ + V + 1 := by omega

/-- Escape alternative: a template either hits or escapes;
no third case at the level of a predicate. -/
theorem hit_or_escape (p : Prop) [Decidable p] : p ∨ ¬ p :=
  Classical.em p

/-- Count bound does not give pointwise coverage. -/
theorem bound_not_pointwise :
    ({0, 2} : Finset ℕ).card ≤ 2 ∧ 1 ∉ ({0, 2} : Finset ℕ) := by
  decide

end CollatzConjecture.DonorTemplateBoundCore
