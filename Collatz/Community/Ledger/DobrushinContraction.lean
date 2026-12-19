import Mathlib

namespace DobrushinContraction

variable {ι : Type*} [Fintype ι] {R : ι → ι → ℝ} {δ : ℝ}

/-- If every entry of a row-stochastic matrix is at least `δ`, then
`card * δ ≤ 1`. -/
theorem card_mul_delta_le_one
    (hrow : ∀ i, ∑ j, R i j = 1)
    (hδ : ∀ i j, δ ≤ R i j) :
    (Fintype.card ι : ℝ) * δ ≤ 1 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · obtain ⟨i⟩ := h
    calc (Fintype.card ι : ℝ) * δ
        = ∑ _j : ι, δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ j, R i j := Finset.sum_le_sum fun j _ => hδ i j
      _ = 1 := hrow i

/-- Dobrushin contraction: a row-stochastic matrix with all entries at
least `δ` contracts zero-sum vectors in `L¹` by the factor
`1 - card * δ`. -/
theorem l1_contraction
    (hrow : ∀ i, ∑ j, R i j = 1)
    (hδ : ∀ i j, δ ≤ R i j)
    {v : ι → ℝ} (hv : ∑ i, v i = 0) :
    ∑ j, |∑ i, v i * R i j| ≤ (1 - (Fintype.card ι : ℝ) * δ) * ∑ i, |v i| := by
  have hshift : ∀ j, ∑ i, v i * R i j = ∑ i, v i * (R i j - δ) := by
    intro j
    have : ∑ i, v i * (R i j - δ) = (∑ i, v i * R i j) - δ * ∑ i, v i := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hv, mul_zero, sub_zero]
  have hrowS : ∀ i, ∑ j, (R i j - δ) = 1 - (Fintype.card ι : ℝ) * δ := by
    intro i
    rw [Finset.sum_sub_distrib, hrow i, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  calc ∑ j, |∑ i, v i * R i j|
      = ∑ j, |∑ i, v i * (R i j - δ)| := by
        exact Finset.sum_congr rfl fun j _ => by rw [hshift j]
    _ ≤ ∑ j, ∑ i, |v i| * (R i j - δ) := by
        apply Finset.sum_le_sum
        intro j _
        calc |∑ i, v i * (R i j - δ)|
            ≤ ∑ i, |v i * (R i j - δ)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i, |v i| * (R i j - δ) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [abs_mul,
                abs_of_nonneg (show (0 : ℝ) ≤ R i j - δ by linarith [hδ i j])]
    _ = ∑ i, |v i| * (∑ j, (R i j - δ)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    _ = (1 - (Fintype.card ι : ℝ) * δ) * ∑ i, |v i| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hrowS i]; ring

/-- Bounded readout estimate: `|∑ vᵢ fᵢ| ≤ M * ∑ |vᵢ|` when `|fᵢ| ≤ M`. -/
theorem abs_sum_mul_le {v f : ι → ℝ} {M : ℝ} (hf : ∀ i, |f i| ≤ M) :
    |∑ i, v i * f i| ≤ M * ∑ i, |v i| := by
  calc |∑ i, v i * f i|
      ≤ ∑ i, |v i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, M * |v i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        calc |v i| * |f i| ≤ |v i| * M :=
              mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
          _ = M * |v i| := by ring
    _ = M * ∑ i, |v i| := (Finset.mul_sum ..).symm

end DobrushinContraction
