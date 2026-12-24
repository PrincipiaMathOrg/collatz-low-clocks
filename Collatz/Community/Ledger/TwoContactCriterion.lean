import Mathlib.Tactic

namespace CollatzConjecture.TwoContactCriterion

/-- Bounded-extra criterion, exponent form: if the density exponent
    `a` and offset exponent `b` satisfy `a + b ≤ c` (explicit
    hypothesis; identification with first-buyer data unproved), then
    each is at most `c` when the other is nonnegative. -/
theorem exponent_bounds {a b c : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b ≤ c) : a ≤ c ∧ b ≤ c := by
  constructor <;> linarith

/-- Linear delay rate: delay `D t = D0 + r * t` with `r ≤ R` is at
    most `D0 + R * t` for `t ≥ 0`. -/
theorem linear_delay_bound {D0 r R t : ℚ} (hr : r ≤ R) (ht : 0 ≤ t) :
    D0 + r * t ≤ D0 + R * t := by
  have := mul_le_mul_of_nonneg_right hr ht
  linarith

/-- Two-contact combination: two contacts with delays bounded by
    `D0 + R * t` each have total delay at most `2 * (D0 + R * t)`,
    under the explicit per-contact bounds. -/
theorem two_contact_total {d1 d2 D0 R t : ℚ}
    (h1 : d1 ≤ D0 + R * t) (h2 : d2 ≤ D0 + R * t) :
    d1 + d2 ≤ 2 * (D0 + R * t) := by linarith

/-- Bounded extra: if extra `e ≤ E` and base cost `base ≤ B`, total
    `base + e ≤ B + E`. -/
theorem bounded_extra_total {base e B E : ℚ}
    (hb : base ≤ B) (he : e ≤ E) : base + e ≤ B + E := by linarith

end CollatzConjecture.TwoContactCriterion
