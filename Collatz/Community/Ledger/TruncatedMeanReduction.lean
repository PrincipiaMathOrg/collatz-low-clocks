import Mathlib

/-!
# Truncated-mean reduction: `|mean(f g)| ≤ sup|f| · mean|g|`

The reduction step of the truncated-mean bound (lean-182a0e01bb0b): a weighted average is
controlled by the sup of the weight times the mean absolute value. The resonance half
(`A_ε` injective, only `ε = 0` resonates modulo `3^N`) is
`SignedResonanceNumerator.A_injective` / `eq_zero_of_dvd`.
-/

namespace CollatzConjecture.TruncatedMeanReduction


theorem abs_sum_mul_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {M : ℝ}
    (hM : ∀ i ∈ s, |f i| ≤ M) : |∑ i ∈ s, f i * g i| ≤ M * ∑ i ∈ s, |g i| := by
  calc |∑ i ∈ s, f i * g i| ≤ ∑ i ∈ s, |f i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, M * |g i| := Finset.sum_le_sum fun i hi => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM i hi) (abs_nonneg _)
    _ = M * ∑ i ∈ s, |g i| := by rw [Finset.mul_sum]

/-- Mean form: `|mean_s (f g)| ≤ M · mean_s |g|` when `|f| ≤ M` on `s`. -/
theorem abs_mean_mul_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {M : ℝ}
    (hM : ∀ i ∈ s, |f i| ≤ M) :
    |(∑ i ∈ s, f i * g i) / s.card| ≤ M * ((∑ i ∈ s, |g i|) / s.card) := by
  rw [abs_div, Nat.abs_cast, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (abs_sum_mul_le s f g hM) (Nat.cast_nonneg _)

end CollatzConjecture.TruncatedMeanReduction
