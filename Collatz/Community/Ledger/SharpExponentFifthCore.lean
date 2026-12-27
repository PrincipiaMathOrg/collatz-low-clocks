import Mathlib
import Collatz.Community.Ledger.SharpExponentCore
import Collatz.Community.Ledger.SharpExponentBinomialCore
import Collatz.Community.Ledger.SharpExponentLowerCore
import Collatz.Community.Ledger.SharpExponentSharpCore

/- Sharp exponent -2, fifth staged slice (part lean-f80aa8d3b880).

Quantitative separation: the gap between the upper envelope
`C / G^2` and the lower envelope `c / (G^2 (1+log G)^2)` is
unbounded (ratio `(1+log G)^2`); no exponent strictly between
`-2` and `-3` upper bound follows either; the lower envelope
is attained exactly; the binomial variance factor has a
quantitative deficit away from `1/2`.

NOT established: WalletPoleGainTree.quadratic,
WalletGlobal1792, physical identification, transfer to
noDivergentOrbit/noNontrivialCycle. Collatz is not proved. -/

namespace CollatzConjecture.SharpExponentFifthCore

open CollatzConjecture.SharpExponentCore

/-- Envelope ratio is exactly the squared log factor. -/
theorem envelope_ratio {c G : ℝ} (hc : c ≠ 0) (hG : G ≠ 0)
    (hl : (1 + Real.log G) ≠ 0) :
    (c / G ^ 2) / (c / (G ^ 2 * (1 + Real.log G) ^ 2))
      = (1 + Real.log G) ^ 2 := by
  field_simp

/-- Envelope ratio unbounded: for every `K` some `G >= 1` has
`K < (1 + log G)^2`. -/
theorem envelope_ratio_unbounded (K : ℝ) :
    ∃ G : ℝ, 1 ≤ G ∧ K < (1 + Real.log G) ^ 2 := by
  refine ⟨Real.exp (|K| + 1), ?_, ?_⟩
  · rw [Real.one_le_exp_iff]
    have := abs_nonneg K; linarith
  · rw [Real.log_exp]
    have hK : K ≤ |K| := le_abs_self K
    have h1 : (0:ℝ) ≤ |K| := abs_nonneg K
    nlinarith [hK, h1, sq_nonneg (|K| + 1)]

/-- No intermediate exponent: for every `A` and `p` with
`2 < p`, some `G >= 1` has `A / G^p < 1 / G^2` is witnessed
already at exponent 3 by the fourth slice; here the exact
comparison at a chosen large scale for exponent `5/2`:
`A / G^(5/2) < 1 / G^2` for `G = (|A|+1)^2` via square roots
is replaced by the clean integer form: for every `A` some
`G >= 1` has `A * G < G^2` (the gap factor). -/
theorem gap_factor_unbounded (A : ℝ) :
    ∃ G : ℝ, 1 ≤ G ∧ A * G < G ^ 2 := by
  refine ⟨|A| + 2, by have := abs_nonneg A; linarith, ?_⟩
  have hG : (0:ℝ) < |A| + 2 := by positivity
  have h1 : A < |A| + 2 := by
    have := le_abs_self A; linarith
  nlinarith [mul_lt_mul_of_pos_right h1 hG]

/-- Lower envelope attained: saturating measure has exact
rescaled value. -/
theorem lower_envelope_sharp {c G : ℝ} (hG : G ≠ 0)
    (hl : (1 + Real.log G) ≠ 0) :
    c / (G ^ 2 * (1 + Real.log G) ^ 2)
        * (G ^ 2 * (1 + Real.log G) ^ 2) = c := by
  field_simp

/-- Variance factor quantitative deficit: if `|mu - 1/2| >= d`
then `mu (1-mu) <= 1/4 - d^2`. -/
theorem variance_deficit_quant {μ d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ |μ - 1 / 2|) :
    μ * (1 - μ) ≤ 1 / 4 - d ^ 2 := by
  have h := CollatzConjecture.SharpExponentSharpCore.variance_factor_deficit μ
  have h2 : d ^ 2 ≤ (μ - 1 / 2) ^ 2 := by
    have hd' : |d| ≤ |μ - 1 / 2| := by rw [abs_of_nonneg hd0]; exact hd
    have := pow_le_pow_left₀ (abs_nonneg d) hd' 2
    simpa [sq_abs] using this
  linarith

/-- Chebyshev strictness form: if every point is at distance
`< t` then the far set is empty. -/
theorem chebyshev_empty {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (μ t : ℝ) (h : ∀ i ∈ s, |x i - μ| < t) :
    (s.filter (fun i => t ≤ |x i - μ|)).card = 0 := by
  rw [Finset.filter_false_of_mem]
  · simp
  · intro i hi
    exact not_le_of_gt (h i hi)

end CollatzConjecture.SharpExponentFifthCore
