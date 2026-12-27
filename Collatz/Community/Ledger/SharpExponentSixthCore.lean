import Mathlib
import Collatz.Community.Ledger.SharpExponentFifthCore

/- Sharp exponent -2, sixth staged slice
(part lean-f80aa8d3b880).  Staged-remainder claiming
under clean-pool exhaustion disclosed; no buyer claim.

Quantitative scaling forms:

* Doubling the scale quarters the upper envelope exactly.
* The envelope gap at equal constants is exactly
  `c / G^2 * (1 - 1 / (1 + log G)^2)`, a positive
  fraction of the upper envelope once `G > 1`, `c > 0`.
* The variance factor attains `1/4` only at `mu = 1/2`.
* The rescaled lower envelope `G^2 * lower` tends below
  any positive bound along `G = exp k`: no constant
  lower bound for the rescaled measure exists.
* Chebyshev far-set bound in cardinal form: if all
  squared deviations sum to at most `V`, the far set at
  threshold `t > 0` has card at most `V / t^2`.

NOT established: WalletPoleGainTree.quadratic,
WalletGlobal1792, physical identification, transfer to
noDivergentOrbit/noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.SharpExponentSixthCore

open CollatzConjecture.SharpExponentCore
open CollatzConjecture.SharpExponentFifthCore

/-- Doubling the scale quarters the upper envelope. -/
theorem upper_envelope_double {C G : ℝ} (hG : G ≠ 0) :
    C / (2 * G) ^ 2 = (C / G ^ 2) / 4 := by
  field_simp
  ring

/-- Envelope gap at equal constants, exact form. -/
theorem envelope_gap_exact {c G : ℝ} (hG : G ≠ 0)
    (hl : (1 + Real.log G) ≠ 0) :
    c / G ^ 2 - c / (G ^ 2 * (1 + Real.log G) ^ 2)
      = c / G ^ 2 * (1 - 1 / (1 + Real.log G) ^ 2) := by
  field_simp

/-- The envelope gap is positive for `c > 0`, `G > 1`:
the two envelopes do not meet at any finite scale. -/
theorem envelope_gap_pos {c G : ℝ} (hc : 0 < c) (hG : 1 < G) :
    c / (G ^ 2 * (1 + Real.log G) ^ 2) < c / G ^ 2 := by
  have hlog : 0 < Real.log G := Real.log_pos hG
  have h1 : (1 : ℝ) < (1 + Real.log G) ^ 2 := by nlinarith
  have hG2 : (0 : ℝ) < G ^ 2 := by positivity
  apply div_lt_div_of_pos_left hc hG2
  nlinarith [mul_lt_mul_of_pos_left h1 hG2]

/-- Variance factor attains its maximum only at `1/2`. -/
theorem variance_eq_quarter_iff {μ : ℝ} :
    μ * (1 - μ) = 1 / 4 ↔ μ = 1 / 2 := by
  constructor
  · intro h
    have hsq : (μ - 1 / 2) ^ 2 = 0 := by nlinarith [h]
    have := (pow_eq_zero_iff two_ne_zero).mp hsq
    linarith
  · intro h
    rw [h]
    norm_num

/-- Rescaled lower envelope has no positive lower bound:
along `G = exp k` it is `c / (1 + k)^2`, below any
prescribed positive bound for large `k` when `c > 0`
is fixed... in exact form: for every `eps > 0` some
`k` has `c / (1 + k)^2 < eps` provided `0 < c`. -/
theorem rescaled_lower_no_bound {c eps : ℝ}
    (hc : 0 < c) (heps : 0 < eps) :
    ∃ k : ℕ, c / (1 + k) ^ 2 < eps := by
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.sqrt (c / eps))
  refine ⟨k, ?_⟩
  have hkpos : (0 : ℝ) < (1 + k) := by positivity
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (1 + k) ^ 2)]
  have hsqrt : Real.sqrt (c / eps) < (k : ℝ) := hk
  have h1 : c / eps < (k : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ Real.sqrt (c / eps) :=
      Real.sqrt_nonneg _
    have hsq := pow_lt_pow_left₀ hsqrt hnn (two_ne_zero)
    rwa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ c / eps)] at hsq
  have h2 : c < eps * (k : ℝ) ^ 2 := by
    rw [div_lt_iff₀ heps] at h1
    linarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  nlinarith [h2, heps, mul_nonneg (le_of_lt heps) hk0]

/-- Chebyshev far-set cardinal bound. -/
theorem chebyshev_card_le {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) {μ t V : ℝ} (ht : 0 < t)
    (hV : ∑ i ∈ s, (x i - μ) ^ 2 ≤ V) :
    ((s.filter (fun i => t ≤ |x i - μ|)).card : ℝ)
      ≤ V / t ^ 2 := by
  have hsum : ((s.filter (fun i => t ≤ |x i - μ|)).card : ℝ)
        * t ^ 2
      ≤ ∑ i ∈ s, (x i - μ) ^ 2 := by
    calc ((s.filter (fun i => t ≤ |x i - μ|)).card : ℝ) * t ^ 2
        = ∑ _i ∈ s.filter (fun i => t ≤ |x i - μ|), t ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s.filter (fun i => t ≤ |x i - μ|),
            (x i - μ) ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_filter] at hi
          have h := pow_le_pow_left₀ (le_of_lt ht) hi.2 2
          rwa [sq_abs] at h
      _ ≤ ∑ i ∈ s, (x i - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _)
            (fun i _ _ => sq_nonneg _)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < t ^ 2)]
  linarith [hsum, hV]

end CollatzConjecture.SharpExponentSixthCore
