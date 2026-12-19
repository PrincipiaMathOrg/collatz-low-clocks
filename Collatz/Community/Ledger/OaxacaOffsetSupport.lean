import Mathlib

namespace CollatzConjecture.OaxacaOffsetSupport

/-- Exact three-term Oaxaca decomposition over a finite offset set:
composition + within + interaction. No normalization hypothesis is needed. -/
theorem oaxaca {ι : Type*} (s : Finset ι) (p q u v : ι → ℝ) :
    (∑ i ∈ s, q i * v i) - (∑ i ∈ s, p i * u i)
      = (∑ i ∈ s, (q i - p i) * u i)
        + (∑ i ∈ s, p i * (v i - u i))
        + (∑ i ∈ s, (q i - p i) * (v i - u i)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Two-step offset support, pointwise form: an intermediate offset within
1 of both endpoints puts the endpoints within 2. -/
theorem two_step_offset_le_two {s d : ℤ}
    (h : ∃ m : ℤ, |s - m| ≤ 1 ∧ |m - d| ≤ 1) : |s - d| ≤ 2 := by
  obtain ⟨m, h1, h2⟩ := h
  rw [abs_le] at h1 h2 ⊢
  omega

/-- Two-step offset support, positive-share form: shares are nonnegative;
if the composed two-step share from `s` to `d` (summed over intermediate
offsets in a finite set) is positive, and every positive one-step share
moves the offset by at most 1, then `|s - d| ≤ 2`. -/
theorem two_step_support_le_two {s d : ℤ} (t : Finset ℤ)
    (T₁ T₂ : ℤ → ℤ → ℝ)
    (hnn₁ : ∀ m, 0 ≤ T₁ s m) (hnn₂ : ∀ m, 0 ≤ T₂ m d)
    (hpos : 0 < ∑ m ∈ t, T₁ s m * T₂ m d)
    (h₁ : ∀ m, 0 < T₁ s m → |s - m| ≤ 1)
    (h₂ : ∀ m, 0 < T₂ m d → |m - d| ≤ 1) :
    |s - d| ≤ 2 := by
  obtain ⟨m, -, hne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
  have hprod : 0 < T₁ s m * T₂ m d :=
    lt_of_le_of_ne (mul_nonneg (hnn₁ m) (hnn₂ m)) (Ne.symm hne)
  have hT₁ : 0 < T₁ s m :=
    lt_of_le_of_ne (hnn₁ m) (fun h => by simp [← h] at hprod)
  have hT₂ : 0 < T₂ m d :=
    lt_of_le_of_ne (hnn₂ m) (fun h => by simp [← h] at hprod)
  exact two_step_offset_le_two ⟨m, h₁ m hT₁, h₂ m hT₂⟩

end CollatzConjecture.OaxacaOffsetSupport
