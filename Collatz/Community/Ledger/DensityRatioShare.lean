import Mathlib

/-!
# Merging-mass share versus incident share (n-fed6b6afca §2)

Pieces `i` carry incident × phase weight `a i > 0` and merging mass `w i ≥ 0`; `A`, `W` are the
global totals.  The density ratio of a piece is `ρ_i = (w_i / a_i) / (W / A)`.
For a class `Q` (e.g. one value of `q`), `α_Q = (∑_Q a) / A` and `β_Q = (∑_Q w) / W`.

* `share_identity` : `β_Q / α_Q = (∑_Q a_i ρ_i) / ∑_Q a_i` (the `a`-weighted mean density ratio).
* `share_bound` : `ρ_i ≤ R` on `Q` ⇒ `β_Q ≤ R · α_Q`.
* `alpha17` : `α_17 = 345 · 13436928 / 29786132824265` (`N_17 = 345` incident pieces, all of
  phase measure 1, total weight `29786132824265 / 13436928`, n-eb3cf5f7bb), and
  `0.00015563 < α_17 < 0.00015564`; with `R = 10`, `β_17 < 0.0015564`.
-/

namespace CollatzConjecture.DensityRatioShare

variable {ι : Type*}

theorem share_identity (A W : ℝ) (hA : 0 < A) (hW : 0 < W) (Q : Finset ι) (a w : ι → ℝ)
    (ha : ∀ i ∈ Q, 0 < a i) (hQ : 0 < ∑ i ∈ Q, a i) :
    ((∑ i ∈ Q, w i) / W) / ((∑ i ∈ Q, a i) / A) =
      (∑ i ∈ Q, a i * ((w i / a i) / (W / A))) / ∑ i ∈ Q, a i := by
  have h : ∑ i ∈ Q, a i * ((w i / a i) / (W / A)) = (A / W) * ∑ i ∈ Q, w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have := (ha i hi).ne'
    field_simp
  rw [h]
  field_simp

theorem share_bound (A W R : ℝ) (hA : 0 < A) (hW : 0 < W) (Q : Finset ι) (a w : ι → ℝ)
    (ha : ∀ i ∈ Q, 0 < a i) (hR : ∀ i ∈ Q, (w i / a i) / (W / A) ≤ R) :
    (∑ i ∈ Q, w i) / W ≤ R * ((∑ i ∈ Q, a i) / A) := by
  have hi : ∀ i ∈ Q, w i ≤ R * W / A * a i := by
    intro i hi
    have h1 := hR i hi
    rw [div_le_iff₀ (div_pos hW hA), div_le_iff₀ (ha i hi)] at h1
    calc w i ≤ R * (W / A) * a i := h1
      _ = R * W / A * a i := by ring
  have hs := Finset.sum_le_sum hi
  rw [← Finset.mul_sum] at hs
  rw [div_le_iff₀ hW]
  calc ∑ i ∈ Q, w i ≤ R * W / A * ∑ i ∈ Q, a i := hs
    _ = R * ((∑ i ∈ Q, a i) / A) * W := by field_simp

/-- exact incident × phase share of the `q = 17` class -/
def alpha17 : ℚ := 345 / (29786132824265 / 13436928)

theorem alpha17_eq : alpha17 = 345 * 13436928 / 29786132824265 := by
  unfold alpha17
  norm_num

theorem alpha17_bounds : (0.00015563 : ℚ) < alpha17 ∧ alpha17 < 0.00015564 := by
  rw [alpha17_eq]
  constructor <;> norm_num

theorem beta17_of_R10 (b : ℚ) (hb : b ≤ 10 * alpha17) : b < 0.0015564 := by
  have := alpha17_bounds.2
  linarith

end CollatzConjecture.DensityRatioShare
