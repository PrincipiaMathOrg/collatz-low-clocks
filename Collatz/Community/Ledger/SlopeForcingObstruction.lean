import Mathlib

namespace CollatzConjecture.SlopeForcingObstruction

/-- Sheet identities from the part statement force a five-step gap
between the clock difference and the odd-count difference. The sheet
identities are explicit hypotheses. -/
theorem sheet_gap {j i oU oL w : ℤ}
    (hclock : j - i = 8 + w)
    (hodd : oU - oL = 3 + w) :
    (j - i) - (oU - oL) = 5 := by
  omega

/-- Slope forcing at exponent at least seven caps the sheet density
`1 / 3^(m-u)` at `1/2187`. The empirical bound `7 ≤ m-u` is an explicit
hypothesis, not asserted as a dynamical theorem here. -/
theorem density_cap {m u : ℕ} (h : 7 ≤ m - u) :
    (1 : ℝ) / 3 ^ (m - u) ≤ 1 / 2187 := by
  have hpow : (2187 : ℝ) ≤ 3 ^ (m - u) := by
    have h7 : (3 : ℝ) ^ 7 ≤ 3 ^ (m - u) :=
      pow_le_pow_right₀ (by norm_num) h
    norm_num at h7 ⊢
    exact h7
  exact one_div_le_one_div_of_le (by norm_num) hpow

/-- The forced exponent `m-u ≥ 7` is incompatible with the
`a55 mod 162` requirement `m-u ≤ 2`. -/
theorem exponent_incompatible {m u : ℕ}
    (hforced : 7 ≤ m - u)
    (hneed : m - u ≤ 2) :
    False := by
  omega

/-- Density separation between the forced and needed exponents:
`1/2187 < 1/9`, a factor of `243`. -/
theorem density_separation :
    (1 : ℝ) / 2187 < 1 / 9 ∧ (1 : ℝ) / 9 = 243 * (1 / 2187) := by
  norm_num

/-- Combined obstruction: under the sheet identities, the empirical
exponent forcing, and the density formula, the sheet density is at most
`1/2187` and the small-exponent requirement cannot also hold. -/
theorem combined_obstruction {j i oU oL w : ℤ} {m u : ℕ}
    (hclock : j - i = 8 + w)
    (hodd : oU - oL = 3 + w)
    (hforced : 7 ≤ m - u)
    (hneed : m - u ≤ 2) :
    (j - i) - (oU - oL) = 5 ∧
      (1 : ℝ) / 3 ^ (m - u) ≤ 1 / 2187 ∧ False :=
  ⟨sheet_gap hclock hodd, density_cap hforced,
    exponent_incompatible hforced hneed⟩

end CollatzConjecture.SlopeForcingObstruction
