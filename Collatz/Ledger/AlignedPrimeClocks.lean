import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Mixtures of prime clock laws with different centers -/

namespace CollatzConjecture

open Finset
open scoped Classical

/-- Keep each clock in its own row until subtracting that row's center. -/
noncomputable def alignedClockMixture {ι : Type*} (S : Finset ι)
    (weight : ι → ℝ) (center : ι → ℤ) (clock : ι → ℤ → ℝ) (h : ℤ) : ℝ :=
  ∑ i ∈ S, weight i * clock i (center i + h)

/-- Uniform mass in row-centered clock windows survives every nonnegative mixture. -/
theorem sum_alignedClockMixture_ge {ι : Type*} (S : Finset ι) (W : Finset ℤ)
    (weight : ι → ℝ) (center : ι → ℤ) (clock : ι → ℤ → ℝ) {c : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ weight i)
    (hrow : ∀ i ∈ S, c ≤ ∑ h ∈ W, clock i (center i + h)) :
    (∑ i ∈ S, weight i) * c ≤ ∑ h ∈ W, alignedClockMixture S weight center clock h := by
  calc
    _ = ∑ i ∈ S, weight i * c := sum_mul _ _ _
    _ ≤ ∑ i ∈ S, ∑ h ∈ W, weight i * clock i (center i + h) := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow i hi) (hw i hi)
    _ = _ := sum_comm

/-- A weighted sum of row-comparison errors controls every aligned clock window. -/
theorem sum_alignedClockMixture_abs_sub_le {ι : Type*} (S : Finset ι) (W : Finset ℤ)
    (weight : ι → ℝ) (center : ι → ℤ) (p q : ι → ℤ → ℝ) (err : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ weight i)
    (hrow : ∀ i ∈ S, ∑ h ∈ W, |p i (center i + h) - q i (center i + h)| ≤ err i) :
    ∑ h ∈ W, |alignedClockMixture S weight center p h -
      alignedClockMixture S weight center q h| ≤ ∑ i ∈ S, weight i * err i := by
  calc
    _ ≤ ∑ h ∈ W, ∑ i ∈ S, weight i * |p i (center i + h) - q i (center i + h)| := by
      refine sum_le_sum fun h _ => ?_
      unfold alignedClockMixture
      rw [← sum_sub_distrib]
      simp only [← mul_sub]
      exact (abs_sum_le_sum_abs _ _).trans_eq
        (sum_congr rfl fun i hi => by rw [abs_mul, abs_of_nonneg (hw i hi)])
    _ = ∑ i ∈ S, weight i * (∑ h ∈ W, |p i (center i + h) - q i (center i + h)|) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrow i hi) (hw i hi)

/-- With disjoint row packets, the heavy raw clocks are bounded by the total
tail mass divided by the gap between the threshold and a packet's cap. -/
theorem card_heavyClockMixture_mul_le {ι : Type*} (S : Finset ι) (W : Finset ℤ)
    (main tail : ι → ℤ → ℝ) {cap threshold E : ℝ} (hcap : 0 ≤ cap)
    (hmain : ∀ i ∈ S, ∀ h ∈ W, main i h ≤ cap)
    (hdisj : ∀ h ∈ W, ∀ i ∈ S, ∀ j ∈ S, main i h ≠ 0 → main j h ≠ 0 → i = j)
    (htail : ∀ i ∈ S, ∀ h ∈ W, 0 ≤ tail i h)
    (hE : ∑ h ∈ W, ∑ i ∈ S, tail i h ≤ E) :
    ((W.filter fun h => threshold < ∑ i ∈ S, (main i h + tail i h)).card : ℝ) *
      (threshold-cap) ≤ E := by
  classical
  let V := W.filter fun h => threshold < ∑ i ∈ S, (main i h + tail i h)
  have hmainSum (h : ℤ) (hh : h ∈ W) : ∑ i ∈ S, main i h ≤ cap := by
    by_cases hone : ∃ i ∈ S, main i h ≠ 0
    · obtain ⟨i, hi, hz⟩ := hone
      rw [sum_eq_single_of_mem i hi]
      · exact hmain i hi h hh
      · intro j hj hji
        by_contra hne
        exact hji (hdisj h hh j hj i hi hne hz)
    · rw [sum_eq_zero fun i hi => not_not.mp (fun hn => hone ⟨i, hi, hn⟩)]
      exact hcap
  calc
    _ = ∑ _h ∈ V, (threshold-cap) := by
      change ((V.card : ℝ) * (threshold-cap)) = _
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ h ∈ V, ∑ i ∈ S, tail i h := by
      refine sum_le_sum fun h hh => ?_
      have hsum := (mem_filter.mp hh).2
      rw [sum_add_distrib] at hsum
      linarith only [hsum, hmainSum h (mem_filter.mp hh).1]
    _ ≤ ∑ h ∈ W, ∑ i ∈ S, tail i h :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun h hh _ =>
        sum_nonneg fun i hi => htail i hi h hh
    _ ≤ E := hE

#print axioms sum_alignedClockMixture_ge
#print axioms sum_alignedClockMixture_abs_sub_le
#print axioms card_heavyClockMixture_mul_le

end CollatzConjecture
