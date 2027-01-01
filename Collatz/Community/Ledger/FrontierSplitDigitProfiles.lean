import Mathlib

namespace FrontierSplitDigitProfiles

open Finset

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {p : ι → ℝ}

/-- A centred digit profile: digit values minus their mean sum to zero. -/
theorem centered_digit_sum_zero (hs : s.Nonempty) (d : ι → ℝ) :
    ∑ i ∈ s, (d i - (∑ j ∈ s, d j) / s.card) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hs
  field_simp
  ring

/-- Necessary cancellation: a positive entry in a zero-sum profile forces a
negative entry. -/
theorem exists_neg_of_pos_of_sum_zero (hsum : ∑ i ∈ s, p i = 0)
    {a : ι} (ha : a ∈ s) (hpos : 0 < p a) :
    ∃ b ∈ s, p b < 0 := by
  by_contra h
  push_neg at h
  have hle : ∑ i ∈ s, p i ≤ 0 := by
    rw [hsum]
  have hpos_sum : 0 < ∑ i ∈ s, p i :=
    Finset.sum_pos' (fun i hi => h i hi) ⟨a, ha, hpos⟩
  linarith

theorem exists_pos_of_neg_of_sum_zero (hsum : ∑ i ∈ s, p i = 0)
    {a : ι} (ha : a ∈ s) (hneg : p a < 0) :
    ∃ b ∈ s, 0 < p b := by
  by_contra h
  push_neg at h
  have hneg_sum : ∑ i ∈ s, p i < 0 :=
    Finset.sum_neg' (fun i hi => h i hi) ⟨a, ha, hneg⟩
  linarith

/-- Positive and negative parts of a zero-sum profile cancel exactly. -/
theorem sum_pos_part_eq_neg_part (hsum : ∑ i ∈ s, p i = 0) :
    ∑ i ∈ s.filter (fun i => 0 < p i), p i
      = - ∑ i ∈ s.filter (fun i => p i < 0), p i := by
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun i => 0 < p i) p
  have hzero : ∑ i ∈ s.filter (fun i => ¬ 0 < p i), p i
      = ∑ i ∈ s.filter (fun i => p i < 0), p i := by
    symm
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, not_lt.mpr (le_of_lt hi.2)⟩
    · intro i hi hnot
      simp only [Finset.mem_filter] at hi hnot
      have hle : p i ≤ 0 := le_of_not_gt hi.2
      by_contra hne
      exact hnot ⟨hi.1, lt_of_le_of_ne hle hne⟩
  rw [hsum] at hsplit
  rw [hzero] at hsplit
  linarith

/-- Split bound: any sub-frontier sum is bounded by its absolute profile mass. -/
theorem abs_split_le (t : Finset ι) :
    |∑ i ∈ t, p i| ≤ ∑ i ∈ t, |p i| :=
  Finset.abs_sum_le_sum_abs _ _

/-- For a zero-sum profile, a split sum equals minus the complementary sum,
so it is bounded by either side's absolute mass. -/
theorem split_eq_neg_compl (hsum : ∑ i ∈ s, p i = 0) {t : Finset ι} (ht : t ⊆ s) :
    ∑ i ∈ t, p i = - ∑ i ∈ s \ t, p i := by
  have h := Finset.sum_sdiff ht (f := p)
  rw [hsum] at h
  linarith

theorem abs_split_le_min (hsum : ∑ i ∈ s, p i = 0) {t : Finset ι} (ht : t ⊆ s) :
    |∑ i ∈ t, p i| ≤ min (∑ i ∈ t, |p i|) (∑ i ∈ s \ t, |p i|) := by
  apply le_min
  · exact abs_split_le t
  · rw [split_eq_neg_compl hsum ht, abs_neg]
    exact abs_split_le (s \ t)

/-- If a zero-sum profile is everywhere nonnegative, it is identically zero
on the frontier: no one-sided profile can cancel. -/
theorem eq_zero_of_nonneg_of_sum_zero (hsum : ∑ i ∈ s, p i = 0)
    (hnn : ∀ i ∈ s, 0 ≤ p i) {a : ι} (ha : a ∈ s) : p a = 0 := by
  by_contra hne
  have hpos : 0 < p a := lt_of_le_of_ne (hnn a ha) (Ne.symm hne)
  obtain ⟨b, hb, hneg⟩ := exists_neg_of_pos_of_sum_zero hsum ha hpos
  exact absurd (hnn b hb) (not_le_of_gt hneg)

end FrontierSplitDigitProfiles
