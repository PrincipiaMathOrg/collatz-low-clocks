import Mathlib

/-!
# Ratio readout algebra (n-ca51467c7a)

Finite lists `S_i > 0`, `P_i`, ratios `γ_i = P_i / S_i`, over a nonempty finset of size `n`:

1. `pooled_eq_weighted`: `(∑ P)/(∑ S) = ∑ (S_i/∑ S) γ_i`;
2. `mean_ratio_sub_pooled`: `mean γ - (∑ P)/(∑ S) = -Cov_pop(S, γ) / mean S`,
   `Cov_pop = (1/n) ∑ (S_i - mean S)(γ_i - mean γ)`;
3. `fieller_iff` (pure ring identity, no sign hypotheses):
   `(P̄ - θ S̄)^2 ≤ t^2 (v_P - 2θ c + θ^2 v_S) ↔ A θ^2 + B θ + C ≤ 0` with
   `A = S̄^2 - t^2 v_S`, `B = -2 P̄ S̄ + 2 t^2 c`, `C = P̄^2 - t^2 v_P`.
-/

namespace CollatzConjecture.RatioReadoutAlgebra


open Finset

variable {ι : Type*} (s : Finset ι) (S P : ι → ℝ)

/-- Pooled ratio is the `S`-weighted mean of the ratios. -/
theorem pooled_eq_weighted (hS : ∀ i ∈ s, 0 < S i) :
    (∑ i ∈ s, P i) / (∑ i ∈ s, S i) = ∑ i ∈ s, (S i / ∑ j ∈ s, S j) * (P i / S i) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := (hS i hi).ne'
  field_simp

/-- Expansion of a centred cross sum. -/
theorem centred_sum (g : ι → ℝ) (a b : ℝ) :
    ∑ i ∈ s, (S i - a) * (g i - b) =
      ∑ i ∈ s, S i * g i - b * ∑ i ∈ s, S i - a * ∑ i ∈ s, g i + s.card * a * b := by
  rw [Finset.sum_congr rfl fun i _ => show (S i - a) * (g i - b) =
    S i * g i - b * S i - a * g i + a * b by ring]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- Mean of ratios minus pooled ratio is `-Cov_pop(S, γ)/mean S`. -/
theorem mean_ratio_sub_pooled (hs : s.Nonempty) (hS : ∀ i ∈ s, 0 < S i) :
    (∑ i ∈ s, P i / S i) / s.card - (∑ i ∈ s, P i) / (∑ i ∈ s, S i) =
      -((1 / s.card) * ∑ i ∈ s, (S i - (∑ j ∈ s, S j) / s.card) *
          (P i / S i - (∑ j ∈ s, P j / S j) / s.card)) / ((∑ j ∈ s, S j) / s.card) := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hSum : 0 < ∑ j ∈ s, S j := Finset.sum_pos hS hs
  have key : ∑ i ∈ s, S i * (P i / S i) = ∑ i ∈ s, P i :=
    Finset.sum_congr rfl fun i hi => by have := (hS i hi).ne'; field_simp
  rw [centred_sum, key]
  field_simp
  ring

/-- Fieller's inequality is the quadratic `A θ^2 + B θ + C ≤ 0`. -/
theorem fieller_iff (Pb Sb vP vS c t θ : ℝ) :
    (Pb - θ * Sb) ^ 2 ≤ t ^ 2 * (vP - 2 * θ * c + θ ^ 2 * vS) ↔
      (Sb ^ 2 - t ^ 2 * vS) * θ ^ 2 + (-2 * Pb * Sb + 2 * t ^ 2 * c) * θ +
        (Pb ^ 2 - t ^ 2 * vP) ≤ 0 := by
  rw [← sub_nonpos]
  constructor <;> intro h <;> linarith [show (Pb - θ * Sb) ^ 2 - t ^ 2 * (vP - 2 * θ * c + θ ^ 2 * vS)
    = (Sb ^ 2 - t ^ 2 * vS) * θ ^ 2 + (-2 * Pb * Sb + 2 * t ^ 2 * c) * θ +
        (Pb ^ 2 - t ^ 2 * vP) by ring]

end CollatzConjecture.RatioReadoutAlgebra
