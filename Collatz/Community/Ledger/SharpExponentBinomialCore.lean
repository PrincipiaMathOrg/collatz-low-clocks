import Mathlib
import Collatz.Community.Ledger.SharpExponentCore

/- Sharp exponent -2, binomial Chebyshev slice
(part lean-f80aa8d3b880).

Deepens SharpExponentCore with the finite binomial variance bound:
for `0/1`-valued `x` on a finset with mean `mu` (i.e.
`sum x = card * mu`), the squared deviation is exactly
`card * mu * (1 - mu) <= card / 4`.  Combined with the landed
finite Chebyshev, the count of points at distance at least `t`
from `mu` satisfies `count * t^2 <= card / 4`; at scale `t = G`
this is the exponent `-2` shape `count * G^2 <= card / 4`.

NOT established here: WalletPoleGainTree.quadratic,
WalletGlobal1792, the actual one-arm old-purchase identification,
and any transfer to noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.SharpExponentBinomialCore

open CollatzConjecture.SharpExponentCore

/-- Binomial variance identity for `0/1` data. -/
theorem bernoulli_variance {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (μ : ℝ) (hx : ∀ i ∈ s, x i = 0 ∨ x i = 1)
    (hμ : ∑ i ∈ s, x i = s.card * μ) :
    ∑ i ∈ s, (x i - μ) ^ 2 = s.card * μ * (1 - μ) := by
  have hsq : ∀ i ∈ s, (x i) ^ 2 = x i := by
    intro i hi
    rcases hx i hi with h | h <;> rw [h] <;> norm_num
  have hexpand : ∑ i ∈ s, (x i - μ) ^ 2
      = (∑ i ∈ s, x i) - 2 * μ * (∑ i ∈ s, x i)
        + s.card * μ ^ 2 := by
    rw [Finset.sum_congr rfl (g := fun i => x i - 2 * μ * x i + μ ^ 2)
      (by intro i hi; linear_combination hsq i hi)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hexpand, hμ]
  ring

/-- Binomial variance is at most `card / 4`. -/
theorem bernoulli_variance_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (μ : ℝ) (hx : ∀ i ∈ s, x i = 0 ∨ x i = 1)
    (hμ : ∑ i ∈ s, x i = s.card * μ)
    (_hμ0 : 0 ≤ μ) (_hμ1 : μ ≤ 1) :
    ∑ i ∈ s, (x i - μ) ^ 2 ≤ s.card / 4 := by
  rw [bernoulli_variance s x μ hx hμ]
  have h14 : μ * (1 - μ) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (μ - 1 / 2)]
  have hcard : (0 : ℝ) ≤ s.card := by positivity
  calc (s.card : ℝ) * μ * (1 - μ)
      = s.card * (μ * (1 - μ)) := by ring
    _ ≤ s.card * (1 / 4) :=
        mul_le_mul_of_nonneg_left h14 hcard
    _ = s.card / 4 := by ring

/-- Binomial Chebyshev: tail count times `t^2` at most `card / 4`. -/
theorem bernoulli_chebyshev {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (μ t : ℝ) (hx : ∀ i ∈ s, x i = 0 ∨ x i = 1)
    (hμ : ∑ i ∈ s, x i = s.card * μ)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (ht : 0 ≤ t) :
    (s.filter (fun i => t ≤ |x i - μ|)).card * t ^ 2
      ≤ s.card / 4 :=
  le_trans (chebyshev_finite s x μ t ht)
    (bernoulli_variance_le s x μ hx hμ hμ0 hμ1)

/-- Exponent `-2` shape at scale `G`. -/
theorem bernoulli_exponent_shape {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (μ G : ℝ) (hx : ∀ i ∈ s, x i = 0 ∨ x i = 1)
    (hμ : ∑ i ∈ s, x i = s.card * μ)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hG : 0 ≤ G) :
    (s.filter (fun i => G ≤ |x i - μ|)).card * G ^ 2
      ≤ s.card / 4 :=
  bernoulli_chebyshev s x μ G hx hμ hμ0 hμ1 hG

/-- Sanity check: variance factor at `mu = 1/2` is `1/4`. -/
theorem example_variance_factor :
    (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num

end CollatzConjecture.SharpExponentBinomialCore
