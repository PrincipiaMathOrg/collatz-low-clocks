import Mathlib
import Collatz.Community.Ledger.PhaseEnvelopeSharpCore

/- Finite-digit phase envelope, fourth staged slice
(part lean-54ee176257b6).

Abstract sharpness forms around the envelope ratio
`r(p) = p / (2 - p)` and the finite mixture defect `(1 - p)^L`,
for `p in (0, 1/4]`:

* there is no positive lower bound for `r(p)` uniform over
  `p in (0, 1/4]`: for every `eps > 0` some admissible `p` has
  `r(p) < eps`, so any envelope lower bound must degenerate as
  `p -> 0`;
* conversely the mass defect is uniformly large at fixed level:
  `(3/4)^L <= (1 - p)^L` for every admissible `p`, so no choice
  of `p in (0, 1/4]` makes a level-`L` truncation closer to a
  probability mixture than the endpoint defect;
* the exact tail-block mass `sum_{j=L}^{L+M-1} p (1-p)^j`
  equals `(1-p)^L * (1 - (1-p)^M)`;
* mixture mass is strictly increasing in the level `L`, and
  consecutive defects have exact ratio `1 - p`.

NOT established here: the operator on `(Z / 3^s)^x`, the
resolvent identity for the actual operator, the primitive
Fourier norm lower bound, fiber orthogonality, the
`lambda_m -> r` identification, or any transfer to
noDivergentOrbit or noNontrivialCycle. Collatz is not proved. -/

namespace CollatzConjecture.PhaseEnvelopeFourthCore

open CollatzConjecture.PhaseEnvelopeSharpCore

/-- The envelope ratio is below `p` itself on the admissible
range, since the denominator exceeds `1`. -/
theorem ratio_lt_self {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4) :
    p / (2 - p) < p := by
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 - p)]
  nlinarith

/-- No positive lower bound for the envelope ratio is uniform
over `p in (0, 1/4]`. -/
theorem no_uniform_envelope (eps : ℝ) (heps : 0 < eps) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 / 4 ∧ p / (2 - p) < eps := by
  refine ⟨min (1 / 8) (eps / 2), by positivity, ?_, ?_⟩
  · exact le_trans (min_le_left _ _) (by norm_num)
  · have h1 : min (1 / 8 : ℝ) (eps / 2) ≤ eps / 2 := min_le_right _ _
    have h2 : (0 : ℝ) < min (1 / 8) (eps / 2) := by positivity
    have h3 : min (1 / 8 : ℝ) (eps / 2) ≤ 1 / 4 :=
      le_trans (min_le_left _ _) (by norm_num)
    exact lt_of_lt_of_le (ratio_lt_self h2 h3) (by linarith)

/-- The mass defect at fixed level is at least the endpoint
defect `(3/4)^L`, uniformly over admissible `p`. -/
theorem defect_uniform_lower {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (L : ℕ) :
    (3 / 4 : ℝ) ^ L ≤ (1 - p) ^ L := by
  apply pow_le_pow_left₀ (by norm_num)
  linarith

/-- Exact tail-block mass of the geometric mixture. -/
theorem tail_block_mass {p : ℝ} (L M : ℕ) :
    ∑ j ∈ Finset.Ico L (L + M), p * (1 - p) ^ j
      = (1 - p) ^ L * (1 - (1 - p) ^ M) := by
  rw [Finset.sum_Ico_eq_sub _ (Nat.le_add_right L M)]
  have h1 := finite_mixture_mass (p := p) (L + M)
  have h2 := finite_mixture_mass (p := p) L
  rw [h1, h2, pow_add]
  ring

/-- Mixture mass strictly increases with the level. -/
theorem mixture_mass_strictMono {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (L : ℕ) :
    (∑ j ∈ Finset.range L, p * (1 - p) ^ j)
      < ∑ j ∈ Finset.range (L + 1), p * (1 - p) ^ j := by
  rw [Finset.sum_range_succ]
  have : 0 < p * (1 - p) ^ L :=
    mul_pos hp0 (pow_pos (by linarith) L)
  linarith

/-- Consecutive mass defects have exact ratio `1 - p`. -/
theorem defect_succ {p : ℝ} (L : ℕ) :
    (1 - p) ^ (L + 1) = (1 - p) * (1 - p) ^ L := by
  rw [pow_succ]
  ring

/-- Hence the defect drops by exactly the factor `1 - p` each
level, never reaching zero at finite level. -/
theorem defect_pos_all_levels {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) :
    ∀ L : ℕ, 0 < (1 - p) ^ L ∧ (3 / 4 : ℝ) ^ L ≤ (1 - p) ^ L :=
  fun L => ⟨mass_defect_pos hp0 hp L, defect_uniform_lower hp0 hp L⟩

end CollatzConjecture.PhaseEnvelopeFourthCore
