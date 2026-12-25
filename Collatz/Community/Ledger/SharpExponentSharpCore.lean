import Mathlib
import Collatz.Community.Ledger.SharpExponentCore
import Collatz.Community.Ledger.SharpExponentBinomialCore
import Collatz.Community.Ledger.SharpExponentLowerCore

/- Sharp exponent -2, sharpness slice (part lean-f80aa8d3b880).

Fourth staged slice: the exponent `-2` envelopes landed earlier
cannot be improved from the envelope hypotheses alone.

* the upper envelope is attained: `measure = C / G^2` has
  `measure * G^2 = C`;
* no `G^-3` upper follows: for every `A` there is `G >= 1` with
  `A / G^3 < 1 / G^2`, so a measure saturating `1 / G^2` violates
  any fixed `A / G^3` bound at that `G`;
* the logarithmic factor in the lower envelope cannot be dropped
  uniformly: for every `c' > 0` there is `G >= 1` with
  `1 / (G^2 (1 + log G)^2) < c' / G^2`;
* Chebyshev is attained when every point is at distance exactly
  `t` from the centre, and the binomial variance factor
  `mu (1 - mu)` attains `1/4` only at `mu = 1/2` in the sense
  `1/4 - mu (1 - mu) = (mu - 1/2)^2`.

NOT established here: WalletPoleGainTree.quadratic,
WalletGlobal1792, physical one-arm identification, and any
transfer to noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.SharpExponentSharpCore

open CollatzConjecture.SharpExponentCore

/-- Upper envelope attained: saturating measure has exact ratio. -/
theorem upper_envelope_sharp {C G : ℝ} (hG : G ≠ 0) :
    C / G ^ 2 * G ^ 2 = C := by field_simp

/-- No `G^-3` upper bound follows from the `G^-2` envelope alone. -/
theorem no_cube_upper (A : ℝ) :
    ∃ G : ℝ, 1 ≤ G ∧ A / G ^ 3 < 1 / G ^ 2 := by
  refine ⟨|A| + 1, by
    have := abs_nonneg A; linarith, ?_⟩
  have hG : (0 : ℝ) < |A| + 1 := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : A < |A| + 1 := by
    have := le_abs_self A; linarith
  nlinarith [h1, hG, sq_pos_of_pos hG]

/-- The logarithmic factor cannot be dropped uniformly from the
lower envelope: for every `c' > 0` some `G >= 1` has
`1 / (G^2 (1 + log G)^2) < c' / G^2`. -/
theorem log_factor_needed {c' : ℝ} (hc' : 0 < c') :
    ∃ G : ℝ, 1 ≤ G ∧
      1 / (G ^ 2 * (1 + Real.log G) ^ 2) < c' / G ^ 2 := by
  refine ⟨Real.exp (1 / c'), ?_, ?_⟩
  · rw [Real.one_le_exp_iff]
    positivity
  · have hlog : Real.log (Real.exp (1 / c')) = 1 / c' :=
      Real.log_exp _
    have hG : (0 : ℝ) < Real.exp (1 / c') := Real.exp_pos _
    rw [hlog, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : (1 : ℝ) < c' * (1 + 1 / c') ^ 2 := by
      have h2 : (1 : ℝ) / c' ≤ (1 + 1 / c') ^ 2 := by
        have h3 : (0 : ℝ) ≤ 1 / c' := by positivity
        nlinarith [h3, sq_nonneg (1 / c')]
      have h4 : c' * (1 / c') = 1 := by field_simp
      nlinarith [h2, hc', h4,
        mul_lt_mul_of_pos_left (show (1:ℝ) / c' < (1 + 1 / c') ^ 2 by
          have h3 : (0 : ℝ) < 1 / c' := by positivity
          nlinarith [h3]) hc']
    nlinarith [h1, sq_pos_of_pos hG]

/-- Chebyshev attained: all points at distance exactly `t`. -/
theorem chebyshev_sharp {ι : Type*} (s : Finset ι) (μ t : ℝ)
    (ht : 0 ≤ t) :
    (s.filter (fun _i => t ≤ |(μ + t) - μ|)).card * t ^ 2
      = ∑ _i ∈ s, ((μ + t) - μ) ^ 2 := by
  have hdist : |(μ + t) - μ| = t := by
    rw [show (μ + t) - μ = t by ring, abs_of_nonneg ht]
  rw [Finset.filter_true_of_mem (fun i _ => by rw [hdist])]
  simp [show (μ + t) - μ = t by ring]

/-- Variance factor deficit is exactly `(mu - 1/2)^2`. -/
theorem variance_factor_deficit (μ : ℝ) :
    1 / 4 - μ * (1 - μ) = (μ - 1 / 2) ^ 2 := by ring

/-- Sanity check: no-cube countermodel shape at `G = 10`. -/
theorem example_cube : (5 : ℝ) / 10 ^ 3 < 1 / 10 ^ 2 := by norm_num

end CollatzConjecture.SharpExponentSharpCore
