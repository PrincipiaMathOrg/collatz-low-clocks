import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace AveragingNonneg

open Finset

theorem sum_nonneg_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i :=
  Finset.sum_nonneg hf

theorem exists_le_average {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) :
    ∃ i ∈ s, f i ≤ (∑ j ∈ s, f j) / s.card := by
  by_contra h
  push_neg at h
  have hcard : (0 : ℝ) < s.card := by
    exact_mod_cast Finset.card_pos.mpr hs
  have hsum : ∑ _i ∈ s, (∑ j ∈ s, f j) / s.card < ∑ i ∈ s, f i :=
    Finset.sum_lt_sum_of_nonempty hs (fun i hi => h i hi)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  field_simp at hsum
  linarith

theorem exists_average_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) :
    ∃ i ∈ s, (∑ j ∈ s, f j) / s.card ≤ f i := by
  by_contra h
  push_neg at h
  have hcard : (0 : ℝ) < s.card := by
    exact_mod_cast Finset.card_pos.mpr hs
  have hsum : ∑ i ∈ s, f i < ∑ _i ∈ s, (∑ j ∈ s, f j) / s.card :=
    Finset.sum_lt_sum_of_nonempty hs (fun i hi => h i hi)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  field_simp at hsum
  linarith

theorem average_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ (∑ j ∈ s, f j) / s.card := by
  apply div_nonneg (Finset.sum_nonneg hf)
  positivity

theorem weighted_average_le {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i) (M : ℝ)
    (hf : ∀ i ∈ s, f i ≤ M) :
    (∑ i ∈ s, w i * f i) / (∑ i ∈ s, w i) ≤ M := by
  rw [div_le_iff₀ hW]
  calc ∑ i ∈ s, w i * f i ≤ ∑ i ∈ s, w i * M :=
        Finset.sum_le_sum (fun i hi =>
          mul_le_mul_of_nonneg_left (hf i hi) (hw i hi))
    _ = M * ∑ i ∈ s, w i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem le_weighted_average {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i) (m : ℝ)
    (hf : ∀ i ∈ s, m ≤ f i) :
    m ≤ (∑ i ∈ s, w i * f i) / (∑ i ∈ s, w i) := by
  rw [le_div_iff₀ hW]
  calc m * ∑ i ∈ s, w i = ∑ i ∈ s, w i * m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ ≤ ∑ i ∈ s, w i * f i :=
        Finset.sum_le_sum (fun i hi =>
          mul_le_mul_of_nonneg_left (hf i hi) (hw i hi))

#print axioms exists_le_average
#print axioms weighted_average_le

end AveragingNonneg
