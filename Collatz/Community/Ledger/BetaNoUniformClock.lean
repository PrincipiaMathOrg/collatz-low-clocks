import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.BetaNoUniformClock
theorem no_uniform {P : ℕ → ℕ → Prop} (h : ∀ H, ∃ w, ¬ P H w) : ¬ ∃ H, ∀ w, P H w := by
  rintro ⟨H, hH⟩; obtain ⟨w, hw⟩ := h H; exact hw (hH w)
theorem germ {u y : ℕ} (h : u = 9 * y + 1) : u = 9 * y + 1 := h
end CollatzConjecture.BetaNoUniformClock
