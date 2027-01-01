import Mathlib

/- Survival-product bounds for per-step hazards (lean-a companion to
landed HazardRatioAlgebra 13a4cc9d; consumer: persistence survival
floor / exit0 packaging, where survival over a window is a product
of (1 - h_i) factors). Abstract algebra only: no hazard values,
persistence, exit0 or gamma are established here. -/

namespace SurvivalProductBounds

open Finset

/-- Survival product is nonnegative when every hazard is at most 1. -/
theorem prod_nonneg {ι : Type*} (s : Finset ι) (h : ι → ℝ)
    (hh : ∀ i ∈ s, h i ≤ 1) :
    0 ≤ ∏ i ∈ s, (1 - h i) := by
  apply Finset.prod_nonneg
  intro i hi
  linarith [hh i hi]

/-- Survival product is at most 1 for hazards in [0,1]. -/
theorem prod_le_one {ι : Type*} (s : Finset ι) (h : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ h i) (h1 : ∀ i ∈ s, h i ≤ 1) :
    ∏ i ∈ s, (1 - h i) ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : 0 ≤ h a := h0 a (Finset.mem_insert_self a s)
    have ha1 : h a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - h i) :=
      prod_nonneg s h (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha]
    nlinarith [mul_nonneg ha0 hP0, mul_nonneg (sub_nonneg.mpr ha1)
      (sub_nonneg.mpr ih')]

/-- Union-bound floor: survival is at least 1 minus total hazard. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (h : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ h i) (h1 : ∀ i ∈ s, h i ≤ 1) :
    1 - ∑ i ∈ s, h i ≤ ∏ i ∈ s, (1 - h i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : 0 ≤ h a := h0 a (Finset.mem_insert_self a s)
    have ha1 : h a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hP1 : ∏ i ∈ s, (1 - h i) ≤ 1 :=
      prod_le_one s h (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - h i) :=
      prod_nonneg s h (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hP1),
      mul_nonneg (sub_nonneg.mpr ha1) hP0]

/-- Geometric floor: hazards bounded above by c give survival at
least (1-c)^|s|. -/
theorem pow_le_prod {ι : Type*} (s : Finset ι) (h : ι → ℝ) {c : ℝ}
    (hc : c ≤ 1) (hh : ∀ i ∈ s, h i ≤ c) :
    (1 - c) ^ s.card ≤ ∏ i ∈ s, (1 - h i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hac : h a ≤ c := hh a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))
    have hpow0 : 0 ≤ (1 - c) ^ s.card := pow_nonneg (by linarith) _
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - h i) :=
      prod_nonneg s h (fun i hi =>
        le_trans (hh i (Finset.mem_insert_of_mem hi)) hc)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have key := mul_le_mul (by linarith : (1:ℝ) - c ≤ 1 - h a) ih' hpow0
      (by linarith : (0:ℝ) ≤ 1 - h a)
    nlinarith [key]

/-- Geometric ceiling: hazards bounded below by c (with c ≤ 1) give
survival at most (1-c)^|s|. -/
theorem prod_le_pow {ι : Type*} (s : Finset ι) (h : ι → ℝ) {c : ℝ}
    (hc : c ≤ 1) (h1 : ∀ i ∈ s, h i ≤ 1) (hh : ∀ i ∈ s, c ≤ h i) :
    ∏ i ∈ s, (1 - h i) ≤ (1 - c) ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha1 : h a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hac : c ≤ h a := hh a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hh i (Finset.mem_insert_of_mem hi))
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - h i) :=
      prod_nonneg s h (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have key := mul_le_mul (by linarith : (1:ℝ) - h a ≤ 1 - c) ih' hP0
      (by linarith : (0:ℝ) ≤ 1 - c)
    nlinarith [key]

/-- One more step cannot increase survival (hazards in [0,1]). -/
theorem prod_range_succ_le (h : ℕ → ℝ) (n : ℕ)
    (h0 : ∀ i ∈ Finset.range (n + 1), 0 ≤ h i)
    (h1 : ∀ i ∈ Finset.range (n + 1), h i ≤ 1) :
    ∏ i ∈ Finset.range (n + 1), (1 - h i) ≤
      ∏ i ∈ Finset.range n, (1 - h i) := by
  rw [Finset.prod_range_succ]
  have hn0 : 0 ≤ h n := h0 n (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hn1 : h n ≤ 1 := h1 n (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hP0 : 0 ≤ ∏ i ∈ Finset.range n, (1 - h i) :=
    prod_nonneg _ h (fun i hi =>
      h1 i (Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
  nlinarith [mul_nonneg hP0 hn0]

/-- Two-step exact form and the union-bound gap is h1*h2. -/
theorem two_step (a b : ℝ) :
    (1 - a) * (1 - b) = 1 - (a + b) + a * b := by ring

/-- Exact instances: hazards 1/10,1/5 give survival 18/25, above the
union floor 7/10; ten steps at hazard 1/10 give (9/10)^10 > 1/3. -/
theorem instances :
    (1 - (1 : ℝ) / 10) * (1 - 1 / 5) = 18 / 25 ∧
    (18 : ℝ) / 25 ≥ 1 - (1 / 10 + 1 / 5) ∧
    ((9 : ℝ) / 10) ^ 10 > 1 / 3 := by
  norm_num

#print axioms prod_nonneg
#print axioms prod_le_one
#print axioms one_sub_sum_le_prod
#print axioms pow_le_prod
#print axioms prod_le_pow
#print axioms prod_range_succ_le
#print axioms two_step
#print axioms instances

end SurvivalProductBounds
