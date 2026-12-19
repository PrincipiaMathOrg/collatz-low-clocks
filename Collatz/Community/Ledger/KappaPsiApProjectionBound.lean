import Mathlib

/-!
# Kappa/Psi bounds from AP projection (abstract core)

Part `lean-d699636a16ac`. Arithmetic-progression projection does not
amplify a uniform bound: an AP average, and more generally a
nonnegative weighted projection with weights summing to one, is bounded
by the uniform bound on the sampled values. Feeding such a projection
bound `P ≤ J` into the explicit comparison hypotheses
`κ ≤ Λ * P` and `Φ ≤ Λ * P` gives the requested
`κ ≤ Λ * J` and, when `E ≥ 1` and `Λ, J ≥ 0`, `Φ ≤ Λ * E * J`.

No Psi/Phi kernel definition, SG/UF-mix estimate, or Collatz
instantiation is claimed; those comparisons are explicit hypotheses.
-/

namespace KappaPsiApProjectionBound

open Finset

/-- AP average of `f` along `a, a + q, a + 2q, …, a + (n-1)q`. -/
noncomputable def apAverage (f : ℕ → ℝ) (a q n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, f (a + q * i)) / n

/-- AP projection bound: the average is bounded by any uniform bound
on the sampled values. -/
theorem abs_apAverage_le {f : ℕ → ℝ} {a q n : ℕ} {M : ℝ}
    (hn : 0 < n) (hM : ∀ i, |f (a + q * i)| ≤ M) :
    |apAverage f a q n| ≤ M := by
  have hsum : |∑ i ∈ Finset.range n, f (a + q * i)| ≤ n * M := by
    calc |∑ i ∈ Finset.range n, f (a + q * i)|
        ≤ ∑ i ∈ Finset.range n, |f (a + q * i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range n, M :=
          Finset.sum_le_sum fun i _ => hM i
      _ = n * M := by simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [apAverage, abs_div]
  have hMnn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  rw [abs_of_pos hn']
  exact (div_le_iff₀ hn').mpr (by
    calc |∑ i ∈ Finset.range n, f (a + q * i)| ≤ n * M := hsum
      _ = M * n := by ring)

/-- Weighted projection bound: nonnegative weights summing to one do
not amplify a uniform bound. This covers AP projections with
nonuniform step weights. -/
theorem abs_weighted_projection_le {ι : Type*} {s : Finset ι}
    {w f : ι → ℝ} {M : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hM : ∀ i ∈ s, |f i| ≤ M) :
    |∑ i ∈ s, w i * f i| ≤ M := by
  calc |∑ i ∈ s, w i * f i|
      ≤ ∑ i ∈ s, |w i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, w i * |f i| := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_mul, abs_of_nonneg (hw i hi)]
    _ ≤ ∑ i ∈ s, w i * M := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hM i hi) (hw i hi)
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Kappa bound assembly: `κ ≤ Λ * P` and projection bound `P ≤ J`
give `κ ≤ Λ * J` for nonnegative `Λ`. -/
theorem kappa_le {κ Λ P J : ℝ}
    (hΛ : 0 ≤ Λ) (hκ : κ ≤ Λ * P) (hP : P ≤ J) :
    κ ≤ Λ * J :=
  le_trans hκ (mul_le_mul_of_nonneg_left hP hΛ)

/-- Phi bound assembly: `Φ ≤ Λ * P`, `P ≤ J`, `E ≥ 1`, and
nonnegative `Λ, J` give `Φ ≤ Λ * E * J`. -/
theorem phi_le {Φ Λ P J E : ℝ}
    (hΛ : 0 ≤ Λ) (hJ : 0 ≤ J) (hE : 1 ≤ E)
    (hΦ : Φ ≤ Λ * P) (hP : P ≤ J) :
    Φ ≤ Λ * E * J := by
  have h1 : Φ ≤ Λ * J := kappa_le hΛ hΦ hP
  have h2 : Λ * J ≤ Λ * E * J := by
    have hΛJ : 0 ≤ Λ * J := mul_nonneg hΛ hJ
    calc Λ * J = 1 * (Λ * J) := by ring
      _ ≤ E * (Λ * J) :=
          mul_le_mul_of_nonneg_right hE hΛJ
      _ = Λ * E * J := by ring
  exact le_trans h1 h2

/-- Combined statement with the AP average as the projection: if the
sampled values are bounded by `J`, then `κ ≤ Λ * J` and
`Φ ≤ Λ * E * J` under the explicit comparison hypotheses. -/
theorem kappa_phi_le_of_apAverage {f : ℕ → ℝ} {a q n : ℕ}
    {κ Φ Λ J E : ℝ}
    (hn : 0 < n) (hΛ : 0 ≤ Λ) (hJ : 0 ≤ J) (hE : 1 ≤ E)
    (hM : ∀ i, |f (a + q * i)| ≤ J)
    (hκ : κ ≤ Λ * |apAverage f a q n|)
    (hΦ : Φ ≤ Λ * |apAverage f a q n|) :
    κ ≤ Λ * J ∧ Φ ≤ Λ * E * J := by
  have hP : |apAverage f a q n| ≤ J := abs_apAverage_le hn hM
  exact ⟨kappa_le hΛ hκ hP, phi_le hΛ hJ hE hΦ hP⟩

/-- Combined statement with a weighted projection in place of the AP
average. -/
theorem kappa_phi_le_of_weighted {ι : Type*} {s : Finset ι}
    {w f : ι → ℝ} {κ Φ Λ J E : ℝ}
    (hΛ : 0 ≤ Λ) (hJ : 0 ≤ J) (hE : 1 ≤ E)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hM : ∀ i ∈ s, |f i| ≤ J)
    (hκ : κ ≤ Λ * |∑ i ∈ s, w i * f i|)
    (hΦ : Φ ≤ Λ * |∑ i ∈ s, w i * f i|) :
    κ ≤ Λ * J ∧ Φ ≤ Λ * E * J := by
  have hP : |∑ i ∈ s, w i * f i| ≤ J :=
    abs_weighted_projection_le hw hsum hM
  exact ⟨kappa_le hΛ hκ hP, phi_le hΛ hJ hE hΦ hP⟩

end KappaPsiApProjectionBound
