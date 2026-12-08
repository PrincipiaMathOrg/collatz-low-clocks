import Collatz.Ledger.ShortcutSignedSource

/-! # The triangular time average of the signed-source recurrence -/

namespace CollatzConjecture

open Filter Finset Function
open scoped Topology

private theorem sum_range_succ_difference_triangle (H D : ℕ → ℝ)
    (h : ∀ t, H (t + 1) - H t = D t) (M : ℕ) :
    (∑ t ∈ range M, H t) = (M : ℝ) * H 0 +
      ∑ t ∈ range M, ((M : ℝ) - 1 - (t : ℝ)) * D t := by
  have hprefix (j : ℕ) : H j = H 0 + ∑ t ∈ range j, D t := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      linarith only [ih, h j]
  induction M with
  | zero => simp
  | succ M ih =>
    have hweight : (∑ t ∈ range M, (((M + 1 : ℕ) : ℝ) - 1 - (t : ℝ)) * D t) =
        (∑ t ∈ range M, ((M : ℝ) - 1 - (t : ℝ)) * D t) + ∑ t ∈ range M, D t := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      push_cast
      ring
    rw [sum_range_succ, ih, hprefix M, sum_range_succ, hweight]
    push_cast
    ring

/-- Summing the first-step signed recurrence gives each source contrast
the number of later clocks in the observation window as its weight. -/
theorem sum_shortcutEndpointOddContrast_eq_signedSource_triangle (M : ℕ) :
    (∑ t ∈ range M, shortcutEndpointOddContrast t) =
      (M : ℝ) * shortcutEndpointOddContrast 0 +
      (3 / 2 : ℝ) * ∑ t ∈ range M, ((M : ℝ) - 1 - (t : ℝ)) *
        (shortcutSignedSourceContrast t + shortcutSignedSourceBoundary t) := by
  rw [sum_range_succ_difference_triangle shortcutEndpointOddContrast
    (fun t => (3 / 2 : ℝ) * (shortcutSignedSourceContrast t + shortcutSignedSourceBoundary t))
    shortcutEndpointOddContrast_succ_sub_eq_signedSource M, mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

private theorem shortcutEndpointOddContrast_zero_eq : shortcutEndpointOddContrast 0 = 1 / 2 := by
  norm_num [shortcutEndpointOddContrast, shortcutSurvival, shortcutPrefixCorrection]

/-- An eventual pointwise upper bound tending to zero is enough for the
triangular boundary input. The fixed initial segment costs only `O(M)`. -/
theorem eventually_shortcutSignedSourceBoundary_triangle_upper_of_pointwise
    (hB : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop, shortcutSignedSourceBoundary t ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      (∑ t ∈ range M, ((M : ℝ) - 1 - (t : ℝ)) * shortcutSignedSourceBoundary t) ≤ ε * (M : ℝ)^2 := by
  intro ε hε
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hB (ε / 2) (by positivity))
  let P := fun t => max (shortcutSignedSourceBoundary t) 0
  let C := ∑ t ∈ range A, P t
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * C / ε)
  filter_upwards [eventually_ge_atTop K] with M hM
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hCM : C ≤ ε * (M : ℝ) / 2 := by
    have hKM : (K : ℝ) ≤ M := by exact_mod_cast hM
    have hle := (div_le_iff₀ hε).1 (hK.le.trans hKM)
    linarith only [hle]
  have hP (t : ℕ) : 0 ≤ P t := le_max_right _ _
  have hprefix : (∑ t ∈ range M, if t < A then P t else 0) ≤ C := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun _ ht => mem_range.mpr (mem_filter.mp ht).2) (fun t _ _ => hP t)
  have hbound : (∑ t ∈ range M, (ε / 2 + if t < A then P t else 0)) ≤
      (M : ℝ) * (ε / 2) + C := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    exact add_le_add (le_refl _) hprefix
  calc
    _ ≤ (M : ℝ) * ∑ t ∈ range M, (ε / 2 + if t < A then P t else 0) := by
      rw [mul_sum]
      apply sum_le_sum
      intro t ht
      have ht' : (t : ℝ) + 1 ≤ M := by
        exact_mod_cast Nat.succ_le_of_lt (mem_range.mp ht)
      have hw : 0 ≤ (M : ℝ) - 1 - (t : ℝ) := by linarith
      have hwM : (M : ℝ) - 1 - (t : ℝ) ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) t]
      have hnonneg : 0 ≤ ε / 2 + if t < A then P t else 0 := by
        split <;> linarith [hP t]
      have hpoint : shortcutSignedSourceBoundary t ≤ ε / 2 + if t < A then P t else 0 := by
        by_cases htA : t < A
        · rw [ite_eq_left htA]
          exact (le_max_left (shortcutSignedSourceBoundary t) (0 : ℝ)).trans (by
            change P t ≤ ε / 2 + P t
            linarith)
        · simpa [htA] using hA t (le_of_not_gt htA)
      exact (mul_le_mul_of_nonneg_left hpoint hw).trans (mul_le_mul_of_nonneg_right hwM hnonneg)
    _ ≤ (M : ℝ) * ((M : ℝ) * (ε / 2) + C) := mul_le_mul_of_nonneg_left hbound hM0
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hCM hM0]

/-- A cofinal triangular upper bound on the interior contrast and an
eventual triangular upper bound on the boundary supply the sign estimate. -/
theorem cofinal_shortcutEndpointOddContrast_upper_of_signedSource_triangle
    (hV : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ M ≥ N,
      (∑ t ∈ range M, ((M : ℝ) - 1 - (t : ℝ)) * shortcutSignedSourceContrast t) ≤ ε * (M : ℝ)^2)
    (hB : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      (∑ t ∈ range M, ((M : ℝ) - 1 - (t : ℝ)) * shortcutSignedSourceBoundary t) ≤ ε * (M : ℝ)^2) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ M ≥ N,
      (∑ t ∈ range M, shortcutEndpointOddContrast t) ≤ ε * (M : ℝ)^2 := by
  intro ε hε N
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hB (ε / 6) (by positivity))
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / ε)
  obtain ⟨M, hM, hVM⟩ := hV (ε / 6) (by positivity) (max N (max A L))
  have hMA : A ≤ M := (le_max_left A L).trans ((le_max_right N _).trans hM)
  have hML : (L : ℝ) ≤ M := by exact_mod_cast (le_max_right A L).trans ((le_max_right N _).trans hM)
  have hbase : (M : ℝ) * (1 / 2 : ℝ) ≤ ε * (M : ℝ)^2 / 2 := by
    have hh := (div_le_iff₀ hε).1 (hL.le.trans hML)
    have hhm := mul_le_mul_of_nonneg_right hh (show 0 ≤ (M : ℝ) / 2 by positivity)
    nlinarith only [hhm]
  refine ⟨M, (le_max_left N _).trans hM, ?_⟩
  rw [sum_shortcutEndpointOddContrast_eq_signedSource_triangle, shortcutEndpointOddContrast_zero_eq]
  simp only [mul_add, sum_add_distrib]
  nlinarith only [hbase, hVM, hA M hMA]

end CollatzConjecture
