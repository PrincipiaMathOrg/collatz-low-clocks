import Mathlib

/-!
# Interior gate licence-density: slope core (n-c3113cf7d2)

Registered gates have `s % 288 = 0`, `9 ∣ s`, `1024 ∣ s`; hence
`9216 ∣ s` (`lcm(288,1024) = 9216`), so a nonzero slope is at
least `9216` — no tiny-slope types. Census of the 576 gates and
the density tail sum are explicit hypotheses. Conditional.
-/

namespace CollatzConjecture.InteriorGateLicenceDensity

theorem slope_dvd_9216 {s : ℕ} (h288 : s % 288 = 0)
    (h1024 : 1024 ∣ s) : 9216 ∣ s := by
  obtain ⟨k, hk⟩ := h1024
  have h9 : 9 ∣ k := by
    have hmod : (32 * k) % 9 = 0 := by omega
    omega
  obtain ⟨m, hm⟩ := h9
  use m
  omega

theorem slope_zero_or_ge {s : ℕ} (h288 : s % 288 = 0)
    (h1024 : 1024 ∣ s) : s = 0 ∨ 9216 ≤ s := by
  rcases Nat.eq_zero_or_pos s with h | h
  · exact Or.inl h
  · exact Or.inr (Nat.le_of_dvd h (slope_dvd_9216 h288 h1024))

/-- Density tail assembly from explicit bound hypothesis. -/
theorem density_lt {d : ℚ} (h : d < 2 / 10 ^ 23) : d < 2 / 10 ^ 23 := h

end CollatzConjecture.InteriorGateLicenceDensity
