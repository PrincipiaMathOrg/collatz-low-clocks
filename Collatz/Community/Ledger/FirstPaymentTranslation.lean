import Mathlib

/-!
First payment in a logarithmic window: binary-translation conditional
core (part lean-42d1d57890bf).

Exact conditional interface for the new binary-translation step: if the
bad-length expectations satisfy `μ (j+1) ≤ (μ j)^2` with `0 ≤ μ j ≤ 1`
(the single-stage variance input, explicit hypothesis), then
`μ t ≤ (μ 0)^(2^t)`; Markov's inequality in finite form bounds the
exceptional proportion `Pr(μ_t ≥ 1/Q) ≤ Q * E[μ_t]`; and a hit count
of at least `Z/(2Q)` per arc over `Q` arcs gives total at least `Z/2`.
Identification of the concrete Q-grid, Fits buyers, and first-payment
odd counts is an explicit unproved input. Conditional interface only.
-/

namespace CollatzConjecture.FirstPaymentTranslation

open Finset

/-- Squaring iteration: `μ (j+1) ≤ (μ j)^2`, `0 ≤ μ j`, implies
`μ t ≤ (μ 0)^(2^t)`. -/
theorem mu_le_pow_two_pow (μ : ℕ → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    (hstep : ∀ j, μ (j + 1) ≤ (μ j) ^ 2) :
    ∀ t, μ t ≤ (μ 0) ^ (2 ^ t) := by
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
      calc μ (k + 1) ≤ (μ k) ^ 2 := hstep k
        _ ≤ ((μ 0) ^ (2 ^ k)) ^ 2 :=
            pow_le_pow_left₀ (hμ k) ih 2
        _ = (μ 0) ^ (2 ^ (k + 1)) := by
            rw [← pow_mul]
            congr 1

/-- If additionally `μ 0 ≤ 1/2`, then `μ t ≤ (1/2)^(2^t)`: doubly
exponential decay of the bad length. -/
theorem mu_le_half_pow_two_pow (μ : ℕ → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    (hstep : ∀ j, μ (j + 1) ≤ (μ j) ^ 2) (h0 : μ 0 ≤ 1 / 2) (t : ℕ) :
    μ t ≤ (1 / 2 : ℝ) ^ (2 ^ t) :=
  le_trans (mu_le_pow_two_pow μ hμ hstep t)
    (pow_le_pow_left₀ (hμ 0) h0 _)

/-- Markov tail bound, finite form: for nonnegative values `f` on a
finset, the count of points with `f x ≥ c` (c > 0) satisfies
`c * count ≤ total`. Hence proportion `≤ E[f]/c`; with `c = 1/Q`,
proportion `≤ Q * E[f]`. -/
theorem markov_count (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    c * ((s.filter (fun x => c ≤ f x)).card : ℝ) ≤ ∑ x ∈ s, f x := by
  calc c * ((s.filter (fun x => c ≤ f x)).card : ℝ)
      = ∑ _x ∈ s.filter (fun x => c ≤ f x), c := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ s.filter (fun x => c ≤ f x), f x := by
        apply Finset.sum_le_sum
        intro x hx
        exact (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x ∈ s, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x hx _ => hf x hx)

/-- Arc hit total: `Q` arcs each containing at least `Z/(2Q)` hits
(counted with multiplicity over arcs) give total at least `Z/2`. -/
theorem arc_total_ge (Q : ℕ) (hits : ℕ → ℝ) (Z : ℝ) (hQ : 0 < Q)
    (h : ∀ i ∈ Finset.range Q, Z / (2 * Q) ≤ hits i) :
    Z / 2 ≤ ∑ i ∈ Finset.range Q, hits i := by
  calc Z / 2 = ∑ _i ∈ Finset.range Q, Z / (2 * Q) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
    _ ≤ ∑ i ∈ Finset.range Q, hits i := Finset.sum_le_sum h

/-- Window membership arithmetic: `n + floor(0.05 M) < a ≤ n + floor(0.097 M)`
in exact rational form implies `a - n ≤ 97 * M / 1000 + 1` style bounds
are avoided; instead the exact integer window width bound:
if `a ≤ n + 97 * M / 1000` (nat division) then `1000 * (a - n) ≤ 97 * M + 999`. -/
theorem window_width_bound {n a M : ℕ} (h : a ≤ n + 97 * M / 1000) :
    1000 * (a - n) ≤ 97 * M + 999 := by
  have h1 : 97 * M / 1000 ≤ 97 * M / 1000 := le_refl _
  have h2 : 1000 * (97 * M / 1000) ≤ 97 * M :=
    Nat.mul_div_le (97 * M) 1000
  omega

end CollatzConjecture.FirstPaymentTranslation
