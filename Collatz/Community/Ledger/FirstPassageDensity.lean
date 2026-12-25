import Collatz.Community.Ledger.AllHPaidWitnessBound

-- Sharp first-passage density, registered wallet words
-- (abstract core). Exact letter arithmetic and density-interval
-- interface; wallet/word identification are explicit caller
-- hypotheses, NOT claimed. Row-314 callbacks and both open
-- steps remain open. Collatz not proved.

namespace CollatzConjecture.FirstPassageDensity

theorem letter_probs :
    (1 : ℚ) / 3 + 1 / 27 + 1 / 27 = 11 / 27 := by norm_num

theorem letter_ratios :
    (27 : ℚ) / 128 = 2 * (27 / 256) ∧
    (3 : ℚ) / 2 > 1 ∧ (27 : ℚ) / 128 < 1 := by norm_num

/-- Density interval interface: caller bounds transfer. -/
theorem density_interval {δ lo hi : ℚ}
    (hlo : lo ≤ δ) (hhi : δ ≤ hi) : lo ≤ δ ∧ δ ≤ hi :=
  ⟨hlo, hhi⟩

/-- Exponent uniqueness interface: strictly monotone caller
function has at most one root. -/
theorem exponent_unique {f : ℚ → ℚ}
    (hmono : ∀ a b, a < b → f a < f b) {a b : ℚ}
    (ha : f a = 0) (hb : f b = 0) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := hmono a b h; rw [ha, hb] at this; exact absurd this (lt_irrefl 0)
  · exact h
  · have := hmono b a h; rw [ha, hb] at this; exact absurd this (lt_irrefl 0)

end CollatzConjecture.FirstPassageDensity
