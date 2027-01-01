import Mathlib.Tactic

namespace CollatzConjecture.FrontierWeighting

/-- Frontier weighting ratio: if every frontier weight `w i` lies in
    `[1820, 1821]` times the base weight `s i ≥ 0`, then the total
    `Nx = ∑ w i` satisfies `1820 * S ≤ Nx ≤ 1821 * S` where
    `S = ∑ s i`. -/
theorem ratio_bound {ι : Type*} (t : Finset ι) (w s : ι → ℚ)
    (hs : ∀ i ∈ t, 0 ≤ s i)
    (hlo : ∀ i ∈ t, 1820 * s i ≤ w i)
    (hhi : ∀ i ∈ t, w i ≤ 1821 * s i) :
    1820 * (∑ i ∈ t, s i) ≤ ∑ i ∈ t, w i
      ∧ ∑ i ∈ t, w i ≤ 1821 * (∑ i ∈ t, s i) := by
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum hlo
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum hhi

/-- Ratio form: for `S > 0`, `Nx / S ∈ [1820, 1821]`. -/
theorem ratio_mem {ι : Type*} (t : Finset ι) (w s : ι → ℚ)
    (hs : ∀ i ∈ t, 0 ≤ s i)
    (hlo : ∀ i ∈ t, 1820 * s i ≤ w i)
    (hhi : ∀ i ∈ t, w i ≤ 1821 * s i)
    (hS : 0 < ∑ i ∈ t, s i) :
    1820 ≤ (∑ i ∈ t, w i) / (∑ i ∈ t, s i)
      ∧ (∑ i ∈ t, w i) / (∑ i ∈ t, s i) ≤ 1821 := by
  obtain ⟨h1, h2⟩ := ratio_bound t w s hs hlo hhi
  constructor
  · rw [le_div_iff₀ hS]
    linarith
  · rw [div_le_iff₀ hS]
    linarith

/-- Relative width of the ratio window is `1/1820`. -/
theorem window_width :
    (1821 : ℚ) / 1820 - 1 = 1 / 1820 := by norm_num

end CollatzConjecture.FrontierWeighting
