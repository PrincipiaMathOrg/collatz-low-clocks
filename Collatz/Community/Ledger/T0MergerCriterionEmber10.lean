import Mathlib

namespace CollatzConjecture.T0MergerCriterionEmber10

/-- Post-forced slope of an arm with source slope `A`, forced length `f`,
and forced word containing `b` ones: `3^b * A / 2^f` (rational form of the
integer slope ratio in n-47e0080239). -/
def slope (A : ℚ) (f b : ℕ) : ℚ := (3 : ℚ) ^ b * A / (2 : ℚ) ^ f

/-- Slope criterion (1) of the t=0 merger criterion: under
`f_a = f_h + s` and the multiplied-out slope ratio
`A_a * 3^q = A_h * 2^s` (i.e. `A_a / A_h = 2^s / 3^q`), the post-forced
slopes are equal if and only if `b_a = b_h + q`. -/
theorem slope_eq_iff {A_a A_h : ℚ} {f_a f_h b_a b_h s q : ℕ}
    (hf : f_a = f_h + s) (hA : A_a ≠ 0)
    (hratio : A_a * (3 : ℚ) ^ q = A_h * (2 : ℚ) ^ s) :
    slope A_a f_a b_a = slope A_h f_h b_h ↔ b_a = b_h + q := by
  have h2fh : (2 : ℚ) ^ f_h ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2fhs : (2 : ℚ) ^ (f_h + s) ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · intro h
    unfold slope at h
    rw [hf, div_eq_div_iff h2fhs h2fh, pow_add] at h
    have h' : (3 : ℚ) ^ b_a * A_a = (3 : ℚ) ^ b_h * A_h * (2 : ℚ) ^ s := by
      apply mul_right_cancel₀ h2fh
      linear_combination h
    have h3 : (3 : ℚ) ^ b_a * A_a = (3 : ℚ) ^ (b_h + q) * A_a := by
      rw [pow_add]
      linear_combination h' - (3 : ℚ) ^ b_h * hratio
    have h4 : (3 : ℚ) ^ b_a = (3 : ℚ) ^ (b_h + q) := mul_right_cancel₀ hA h3
    have h5 : (3 : ℕ) ^ b_a = (3 : ℕ) ^ (b_h + q) := by exact_mod_cast h4
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h5
  · intro hb
    subst hb
    unfold slope
    rw [hf, div_eq_div_iff h2fhs h2fh, pow_add (3 : ℚ) b_h q, pow_add (2 : ℚ) f_h s]
    linear_combination (3 : ℚ) ^ b_h * (2 : ℚ) ^ f_h * hratio

/-- Agreement propagation (2): two affine rational functions with equal
slopes that agree at one integer point agree at every integer point. -/
theorem eq_of_slope_eq_of_agree {m₁ m₂ c₁ c₂ : ℚ} (hm : m₁ = m₂) {j₀ : ℤ}
    (h : m₁ * (j₀ : ℚ) + c₁ = m₂ * (j₀ : ℚ) + c₂) (j : ℤ) :
    m₁ * (j : ℚ) + c₁ = m₂ * (j : ℚ) + c₂ := by
  have hc : c₁ = c₂ := by
    rw [hm] at h
    linarith
  rw [hm, hc]

/-- Uniqueness of the agreement point (finite form of (3)): two affine
rational functions with unequal slopes agree at at most one integer
point, so no later first merger exists for the pair. -/
theorem eq_of_ne_slope {m₁ m₂ c₁ c₂ : ℚ} (hm : m₁ ≠ m₂) {j₁ j₂ : ℤ}
    (h₁ : m₁ * (j₁ : ℚ) + c₁ = m₂ * (j₁ : ℚ) + c₂)
    (h₂ : m₁ * (j₂ : ℚ) + c₁ = m₂ * (j₂ : ℚ) + c₂) : j₁ = j₂ := by
  have hdiff : (m₁ - m₂) * ((j₁ : ℚ) - (j₂ : ℚ)) = 0 := by
    linear_combination h₁ - h₂
  rcases mul_eq_zero.mp hdiff with h | h
  · exact absurd (sub_eq_zero.mp h) hm
  · have hcast : (j₁ : ℚ) = (j₂ : ℚ) := by
      have := sub_eq_zero.mp h
      linarith
    exact_mod_cast hcast

/-- Combined t=0 merger criterion: either the slopes are equal
(`b_a = b_h + q`), in which case agreement at one integer parameter
propagates to all integer parameters; or the slopes are unequal
(`b_a ≠ b_h + q`), in which case the agreement point is unique.
`L_I`/`F_0` themselves are not defined in Lean; this finite
disjunction is the version proved. -/
theorem merger_criterion {A_a A_h Ca Ch : ℚ} {f_a f_h b_a b_h s q : ℕ}
    (hf : f_a = f_h + s) (hA : A_a ≠ 0)
    (hratio : A_a * (3 : ℚ) ^ q = A_h * (2 : ℚ) ^ s) :
    (b_a = b_h + q ∧ slope A_a f_a b_a = slope A_h f_h b_h ∧
      ∀ j₀ : ℤ, slope A_a f_a b_a * (j₀ : ℚ) + Ca = slope A_h f_h b_h * (j₀ : ℚ) + Ch →
        ∀ j : ℤ, slope A_a f_a b_a * (j : ℚ) + Ca = slope A_h f_h b_h * (j : ℚ) + Ch)
    ∨ (b_a ≠ b_h + q ∧ slope A_a f_a b_a ≠ slope A_h f_h b_h ∧
      ∀ j₁ j₂ : ℤ, slope A_a f_a b_a * (j₁ : ℚ) + Ca = slope A_h f_h b_h * (j₁ : ℚ) + Ch →
        slope A_a f_a b_a * (j₂ : ℚ) + Ca = slope A_h f_h b_h * (j₂ : ℚ) + Ch → j₁ = j₂) := by
  by_cases hb : b_a = b_h + q
  · have hseq : slope A_a f_a b_a = slope A_h f_h b_h :=
      (slope_eq_iff hf hA hratio).mpr hb
    exact Or.inl ⟨hb, hseq, fun j₀ h j => eq_of_slope_eq_of_agree hseq h j⟩
  · have hseq : slope A_a f_a b_a ≠ slope A_h f_h b_h := fun heq =>
      hb ((slope_eq_iff hf hA hratio).mp heq)
    exact Or.inr ⟨hb, hseq, fun j₁ j₂ h₁ h₂ => eq_of_ne_slope hseq h₁ h₂⟩

end CollatzConjecture.T0MergerCriterionEmber10
