import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

namespace CollatzConjecture.AffineRatioSupremum

open Filter Topology

/-- The affine ratio `(a*t+b)/(c*t+d)` on `t ≥ tmin`, with positive slope
denominator coefficient and positive denominator at the endpoint, has
supremum `max (a/c) ((a*tmin+b)/(c*tmin+d))`: the larger of its limiting
slope ratio and its endpoint value. -/
theorem sSup_affine_ratio_Ici {a b c d tmin : ℝ} (hc : 0 < c)
    (hden : 0 < c * tmin + d) :
    sSup ((fun t => (a * t + b) / (c * t + d)) '' Set.Ici tmin)
      = max (a / c) ((a * tmin + b) / (c * tmin + d)) := by
  set f : ℝ → ℝ := fun t => (a * t + b) / (c * t + d) with hf
  have hden_of : ∀ t ∈ Set.Ici tmin, 0 < c * t + d := by
    intro t ht
    have ht' : tmin ≤ t := ht
    nlinarith [mul_le_mul_of_nonneg_left ht' hc.le]
  have hdiff : ∀ t ∈ Set.Ici tmin,
      f t - a / c = (b * c - a * d) / (c * (c * t + d)) := by
    intro t ht
    have h1 : c ≠ 0 := ne_of_gt hc
    have h2 : c * t + d ≠ 0 := ne_of_gt (hden_of t ht)
    rw [hf]
    simp only []
    have h3 : c * t + d = t * c + d := by ring
    rw [h3] at h2 ⊢
    field_simp
    ring
  have hdiff_min : f tmin - a / c
      = (b * c - a * d) / (c * (c * tmin + d)) :=
    hdiff tmin (Set.mem_Ici.mpr le_rfl)
  have hbound : ∀ t ∈ Set.Ici tmin, f t ≤ max (a / c) (f tmin) := by
    intro t ht
    by_cases hsign : b * c - a * d ≤ 0
    · have hle : f t ≤ a / c := by
        have h := hdiff t ht
        have hnonpos : (b * c - a * d) / (c * (c * t + d)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hsign
            (mul_nonneg hc.le (hden_of t ht).le)
        linarith
      exact le_trans hle (le_max_left _ _)
    · push Not at hsign
      have hle : f t ≤ f tmin := by
        have h1 := hdiff t ht
        have h2 := hdiff_min
        have hden_le : c * (c * tmin + d) ≤ c * (c * t + d) := by
          apply mul_le_mul_of_nonneg_left _ hc.le
          have ht' : tmin ≤ t := ht
          nlinarith [mul_le_mul_of_nonneg_left ht' hc.le]
        have hfrac : (b * c - a * d) / (c * (c * t + d))
            ≤ (b * c - a * d) / (c * (c * tmin + d)) :=
          div_le_div_of_nonneg_left hsign.le (mul_pos hc hden) hden_le
        linarith
      exact le_trans hle (le_max_right _ _)
  have hub : max (a / c) (f tmin) ∈ upperBounds (f '' Set.Ici tmin) := by
    rintro y ⟨t, ht, rfl⟩
    exact hbound t ht
  have hleast : ∀ z ∈ upperBounds (f '' Set.Ici tmin),
      max (a / c) (f tmin) ≤ z := by
    intro z hz
    apply max_le
    · -- a/c is the limit of f (tmin + n), each term ≤ z
      have hlim : Tendsto (fun n : ℕ => f (tmin + n)) atTop (𝓝 (a / c)) := by
        have hdiff_lim : Tendsto
            (fun n : ℕ => (b * c - a * d) / (c * (c * (tmin + n) + d)))
            atTop (𝓝 0) := by
          apply Tendsto.div_atTop tendsto_const_nhds
          apply Tendsto.const_mul_atTop hc
          exact tendsto_atTop_add_const_right atTop d (by
            apply Tendsto.const_mul_atTop hc
            exact tendsto_atTop_add_const_left atTop tmin
              tendsto_natCast_atTop_atTop)
        have heq : (fun n : ℕ => f (tmin + n))
            = fun n : ℕ =>
              a / c + (b * c - a * d) / (c * (c * (tmin + n) + d)) := by
          funext n
          have ht : tmin + (n : ℝ) ∈ Set.Ici tmin := by
            simp only [Set.mem_Ici]
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith
          have h := hdiff (tmin + n) ht
          linarith
        rw [heq]
        simpa using tendsto_const_nhds.add hdiff_lim
      exact le_of_tendsto_of_tendsto' hlim tendsto_const_nhds (fun n => by
        apply hz
        exact ⟨tmin + n, by
          simp only [Set.mem_Ici]
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith, rfl⟩)
    · apply hz
      exact ⟨tmin, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hLUB : IsLUB (f '' Set.Ici tmin) (max (a / c) (f tmin)) :=
    ⟨hub, hleast⟩
  rw [hLUB.csSup_eq ⟨f tmin, tmin, Set.mem_Ici.mpr le_rfl, rfl⟩]

#print axioms sSup_affine_ratio_Ici

end CollatzConjecture.AffineRatioSupremum
