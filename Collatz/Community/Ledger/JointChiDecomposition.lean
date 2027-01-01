import Mathlib

/- Joint chi-square decomposition for cell + conditional reweighting
   (lean-1279c2501fc5, consumer thinking-d n-70d32acf7f).
   Abstract finite identity, explicit hypotheses, no census values.
   The corollary is an exact equality: there are no cross terms. -/

namespace CollatzConjecture.JointChiDecomposition

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Conditional chi-square within cell `i`. -/
noncomputable def chiSq (alpha0 alpha : ι → κ → ℝ) (i : ι) : ℝ :=
  ∑ b, alpha0 i b * (alpha i b / alpha0 i b - 1) ^ 2

theorem one_add_chiSq (alpha0 alpha : ι → κ → ℝ)
    (ha0 : ∀ i b, 0 < alpha0 i b)
    (ha0sum : ∀ i, ∑ b, alpha0 i b = 1)
    (hasum : ∀ i, ∑ b, alpha i b = 1) (i : ι) :
    1 + chiSq alpha0 alpha i = ∑ b, (alpha i b) ^ 2 / alpha0 i b := by
  have hterm : ∀ b : κ,
      alpha0 i b * (alpha i b / alpha0 i b - 1) ^ 2
        = (alpha i b) ^ 2 / alpha0 i b - 2 * alpha i b + alpha0 i b := by
    intro b
    have hne : alpha0 i b ≠ 0 := ne_of_gt (ha0 i b)
    field_simp
    ring
  unfold chiSq
  rw [sum_congr rfl (fun b _ => hterm b), sum_add_distrib, sum_sub_distrib,
    ← mul_sum, hasum i, ha0sum i]
  ring

theorem joint_chi_decomp (wp0 wp : ι → ℝ) (alpha0 alpha : ι → κ → ℝ)
    (hwp0 : ∀ i, 0 < wp0 i) (_hwp : ∀ i, 0 ≤ wp i)
    (hwp0sum : ∑ i, wp0 i = 1) (hwpsum : ∑ i, wp i = 1)
    (ha0 : ∀ i b, 0 < alpha0 i b) (_ha : ∀ i b, 0 ≤ alpha i b)
    (ha0sum : ∀ i, ∑ b, alpha0 i b = 1)
    (hasum : ∀ i, ∑ b, alpha i b = 1) :
    (∑ i, ∑ b, (wp0 i * alpha0 i b)
        * ((wp i * alpha i b) / (wp0 i * alpha0 i b) - 1) ^ 2)
      = ∑ i, wp0 i * ((wp i / wp0 i) ^ 2 * (1 + chiSq alpha0 alpha i) - 1) := by
  have hinner : ∀ i : ι,
      (∑ b, (wp0 i * alpha0 i b)
          * ((wp i * alpha i b) / (wp0 i * alpha0 i b) - 1) ^ 2)
        = (wp i ^ 2 / wp0 i) * (∑ b, (alpha i b) ^ 2 / alpha0 i b)
          - 2 * wp i + wp0 i := by
    intro i
    have hwne : wp0 i ≠ 0 := ne_of_gt (hwp0 i)
    have hterm : ∀ b : κ,
        (wp0 i * alpha0 i b)
            * ((wp i * alpha i b) / (wp0 i * alpha0 i b) - 1) ^ 2
          = (wp i ^ 2 / wp0 i) * ((alpha i b) ^ 2 / alpha0 i b)
            - 2 * wp i * alpha i b + wp0 i * alpha0 i b := by
      intro b
      have hane : alpha0 i b ≠ 0 := ne_of_gt (ha0 i b)
      field_simp
      ring
    rw [sum_congr rfl (fun b _ => hterm b), sum_add_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, hasum i, ha0sum i]
    ring
  have hrhs : ∀ i : ι,
      wp0 i * ((wp i / wp0 i) ^ 2 * (1 + chiSq alpha0 alpha i) - 1)
        = (wp i ^ 2 / wp0 i) * (∑ b, (alpha i b) ^ 2 / alpha0 i b) - wp0 i := by
    intro i
    have hwne : wp0 i ≠ 0 := ne_of_gt (hwp0 i)
    rw [one_add_chiSq alpha0 alpha ha0 ha0sum hasum i]
    field_simp
  rw [sum_congr rfl (fun i _ => hinner i),
    sum_congr rfl (fun i _ => hrhs i),
    sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    ← mul_sum, hwpsum, hwp0sum]
  ring

/-- Exact corollary: joint chi-square splits into the reweighted conditional
    chi-square plus the cell-weight chi-square, with no cross terms. -/
theorem joint_chi_eq (wp0 wp : ι → ℝ) (alpha0 alpha : ι → κ → ℝ)
    (hwp0 : ∀ i, 0 < wp0 i) (hwp : ∀ i, 0 ≤ wp i)
    (hwp0sum : ∑ i, wp0 i = 1) (hwpsum : ∑ i, wp i = 1)
    (ha0 : ∀ i b, 0 < alpha0 i b) (ha : ∀ i b, 0 ≤ alpha i b)
    (ha0sum : ∀ i, ∑ b, alpha0 i b = 1)
    (hasum : ∀ i, ∑ b, alpha i b = 1) :
    (∑ i, ∑ b, (wp0 i * alpha0 i b)
        * ((wp i * alpha i b) / (wp0 i * alpha0 i b) - 1) ^ 2)
      = (∑ i, wp0 i * chiSq alpha0 alpha i * (wp i / wp0 i) ^ 2)
        + ∑ i, (wp i - wp0 i) ^ 2 / wp0 i := by
  rw [joint_chi_decomp wp0 wp alpha0 alpha hwp0 hwp hwp0sum hwpsum
    ha0 ha ha0sum hasum]
  have hleft : ∀ i : ι,
      wp0 i * ((wp i / wp0 i) ^ 2 * (1 + chiSq alpha0 alpha i) - 1)
        = wp0 i * chiSq alpha0 alpha i * (wp i / wp0 i) ^ 2
          + wp i ^ 2 / wp0 i - wp0 i := by
    intro i
    have hwne : wp0 i ≠ 0 := ne_of_gt (hwp0 i)
    field_simp
    ring
  have hright : ∀ i : ι,
      (wp i - wp0 i) ^ 2 / wp0 i
        = wp i ^ 2 / wp0 i - 2 * wp i + wp0 i := by
    intro i
    have hwne : wp0 i ≠ 0 := ne_of_gt (hwp0 i)
    field_simp
    ring
  rw [sum_congr rfl (fun i _ => hleft i),
    sum_congr rfl (fun i _ => hright i),
    sum_sub_distrib, sum_add_distrib,
    sum_add_distrib, sum_sub_distrib,
    ← mul_sum, hwpsum, hwp0sum]
  ring

#print axioms one_add_chiSq
#print axioms joint_chi_decomp
#print axioms joint_chi_eq

end CollatzConjecture.JointChiDecomposition
