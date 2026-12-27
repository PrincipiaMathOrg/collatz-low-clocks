import Mathlib

/-! [lean-i] BACKUP do-not-submit until a delegate is taken properly
and a named consumer asks. General finite weighted tail bounds:
Markov bound for weighted mean, tail weight monotone in threshold,
tail weight at most one. Named consumer: thinking-f survival
conventions / exit0/H-rate toward uniform gamma/StepOnS (same
consumer family as lean-74f603947840). Abstract algebra only;
persistence NOT established. -/

namespace SurvivalTailBounds

/-- Markov: threshold times tail weight is at most weighted mean,
for nonnegative weights and times. -/
theorem markov_weighted {ι : Type*} (s : Finset ι) (w t : ι → ℝ)
    {a : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, 0 ≤ t i) :
    a * ∑ i ∈ s.filter (fun i => a ≤ t i), w i ≤
      ∑ i ∈ s, w i * t i := by
  calc a * ∑ i ∈ s.filter (fun i => a ≤ t i), w i
      = ∑ i ∈ s.filter (fun i => a ≤ t i), a * w i := by
        rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ s.filter (fun i => a ≤ t i), w i * t i := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_filter.mp hi
        have h := mul_le_mul_of_nonneg_right hi'.2 (hw i hi'.1)
        rwa [mul_comm (t i) (w i)] at h
    _ ≤ ∑ i ∈ s, w i * t i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _)
        intro i hi _
        exact mul_nonneg (hw i hi) (ht i hi)

/-- Tail weight is antitone in the threshold for nonnegative
weights. -/
theorem tail_antitone {ι : Type*} (s : Finset ι) (w t : ι → ℝ)
    {a b : ℝ} (hab : a ≤ b) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s.filter (fun i => b ≤ t i), w i ≤
      ∑ i ∈ s.filter (fun i => a ≤ t i), w i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi'.1, le_trans hab hi'.2⟩
  · intro i hi _
    exact hw i (Finset.mem_filter.mp hi).1

/-- Tail weight is at most one when weights are nonnegative and
sum to one. -/
theorem tail_le_one {ι : Type*} (s : Finset ι) (w t : ι → ℝ)
    {a : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s.filter (fun i => a ≤ t i), w i ≤ 1 := by
  calc ∑ i ∈ s.filter (fun i => a ≤ t i), w i
      ≤ ∑ i ∈ s, w i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _)
        intro i hi _
        exact hw i hi
    _ = 1 := hsum

/-- Tail weight is nonnegative for nonnegative weights. -/
theorem tail_nonneg {ι : Type*} (s : Finset ι) (w t : ι → ℝ)
    {a : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ ∑ i ∈ s.filter (fun i => a ≤ t i), w i :=
  Finset.sum_nonneg (fun i hi => hw i (Finset.mem_filter.mp hi).1)

/-- Markov in divided form for a positive threshold. -/
theorem markov_div {ι : Type*} (s : Finset ι) (w t : ι → ℝ)
    {a : ℝ} (ha : 0 < a) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : ∀ i ∈ s, 0 ≤ t i) :
    ∑ i ∈ s.filter (fun i => a ≤ t i), w i ≤
      (∑ i ∈ s, w i * t i) / a := by
  rw [le_div_iff₀ ha]
  have h := markov_weighted s w t hw ht (a := a)
  rwa [mul_comm] at h

/-- At a nonpositive threshold with nonnegative times, tail weight
is the full weight one. -/
theorem tail_eq_one_of_nonpos {ι : Type*} (s : Finset ι) (w t : ι → ℝ)
    {a : ℝ} (ha : a ≤ 0) (ht : ∀ i ∈ s, 0 ≤ t i)
    (hsum : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s.filter (fun i => a ≤ t i), w i = 1 := by
  have hfilter : s.filter (fun i => a ≤ t i) = s := by
    apply Finset.filter_true_of_mem
    intro i hi
    exact le_trans ha (ht i hi)
  rw [hfilter, hsum]

end SurvivalTailBounds
