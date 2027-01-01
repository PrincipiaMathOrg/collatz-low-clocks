import Mathlib

namespace CollatzConjecture.PsiHeavyType

/-- Conditional core for the Psi heavy-type localisation formalisation.
The Jp/Psi/Phi definitions are not supplied in the part or its Agent
chat thread (task text only), so this is the abstract finite
heavy-type localisation: for nonnegative rational type weights and a
positive threshold, the heavy types (weight above threshold) number
at most total mass over threshold, their mass is at most the total,
and every light type has weight at most the threshold. -/
theorem heavy_card_mul_le_total {ι : Type*} (s : Finset ι)
    (w : ι → ℚ) (hw : ∀ i ∈ s, 0 ≤ w i) {θ : ℚ} (hθ : 0 < θ) :
    ((s.filter (fun i => θ < w i)).card : ℚ) * θ ≤ ∑ i ∈ s, w i := by
  have h1 : ((s.filter (fun i => θ < w i)).card : ℚ) * θ
      ≤ ∑ i ∈ s.filter (fun i => θ < w i), w i := by
    have h := Finset.card_nsmul_le_sum (s.filter (fun i => θ < w i)) w θ
      (fun i hi => le_of_lt (Finset.mem_filter.mp hi).2)
    simpa [nsmul_eq_mul] using h
  have h2 : ∑ i ∈ s.filter (fun i => θ < w i), w i ≤ ∑ i ∈ s, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i hi _ => hw i hi)
  exact le_trans h1 h2

theorem heavy_mass_le_total {ι : Type*} (s : Finset ι)
    (w : ι → ℚ) (hw : ∀ i ∈ s, 0 ≤ w i) {θ : ℚ} :
    ∑ i ∈ s.filter (fun i => θ < w i), w i ≤ ∑ i ∈ s, w i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i hi _ => hw i hi)

theorem light_le {ι : Type*} (s : Finset ι) (w : ι → ℚ) {θ : ℚ}
    {i : ι} (hi : i ∈ s) (hlight : ¬ θ < w i) : w i ≤ θ :=
  le_of_not_gt hlight

/-- Localisation assembly: if the total mass is at most `M`, the
heavy-type count times the threshold is at most `M`. -/
theorem heavy_card_mul_le_of_total_le {ι : Type*} (s : Finset ι)
    (w : ι → ℚ) (hw : ∀ i ∈ s, 0 ≤ w i) {θ M : ℚ} (hθ : 0 < θ)
    (hM : ∑ i ∈ s, w i ≤ M) :
    ((s.filter (fun i => θ < w i)).card : ℚ) * θ ≤ M :=
  le_trans (heavy_card_mul_le_total s w hw hθ) hM

end CollatzConjecture.PsiHeavyType
