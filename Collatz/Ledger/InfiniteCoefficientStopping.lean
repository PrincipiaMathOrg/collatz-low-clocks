import Collatz.Ledger.CriticalShortcutPrefixes
import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Ledger.ShortcutOrbitCompression

/-! # Infinite coefficient stopping time and escape -/

namespace CollatzConjecture

open Function

/-- An escaping positive orbit has summable reciprocal heights. The exact
parity moment supplies the rare-word estimate for interval compression. -/
theorem summable_shortcutReciprocals_of_unbounded {n : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    Summable (fun j : ℕ => 1 / (shortcutStep^[j] n : ℝ)) :=
  summable_shortcutReciprocals_of_oddCountTail hn
    (injective_shortcutIterates_of_hasUnboundedOrbit hu) shortcutOddCount_high_card_le

/-- Every escaping positive orbit visits arbitrarily late states with
infinite coefficient stopping time. -/
theorem exists_all_criticalShortcutPrefixes_of_unbounded {n : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) (K : ℕ) :
    ∃ t ≥ K, ∀ H : ℕ, HasCriticalShortcutPrefixes H (shortcutStep^[t] n) := by
  obtain ⟨C, hC⟩ := shortcutCorrection_bounded_of_summable_reciprocals hn
    (summable_shortcutReciprocals_of_unbounded hn hu)
  exact exists_all_criticalShortcutPrefixes_of_unbounded_of_correction_bound hn hu hC K

/-- Subcritical coefficients at some clock for every positive start are
equivalent to the absence of divergent orbits. -/
theorem noDivergentOrbit_iff_finite_coefficientStopping :
    NoDivergentOrbit ↔ ∀ n : ℕ, 0 < n → ∃ h : ℕ, shortcutSlope h n < 2 ^ h := by
  constructor
  · intro hb n hn
    by_contra! h
    have hu : HasUnboundedOrbit n := (hasUnboundedOrbit_iff_criticalShortcutPrefixes hn).2
      (fun H => ⟨0, by simpa [HasCriticalShortcutPrefixes] using (fun j (_ : j ≤ H) => h j)⟩)
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).1 hu (hb n hn)
  · intro h n hn
    by_contra hb
    have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hb
    obtain ⟨t, _, ht⟩ := exists_all_criticalShortcutPrefixes_of_unbounded hn hu 0
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate t n
    have hy : 0 < shortcutStep^[t] n := hi ▸ iterate_collatzStep_pos hn i
    obtain ⟨j, hj⟩ := h _ hy
    exact (not_lt_of_ge (ht j j le_rfl)) hj

end CollatzConjecture
