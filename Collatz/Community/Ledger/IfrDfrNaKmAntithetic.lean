import Mathlib

/- IFR/DFR split multiplicativity, NA/KM log gap, and
antithetic harmonic algebra (delegate lean-b44311fa3de3,
thinking-f). Abstract only: persistence, exit0/H-rate
identification and phase-averaging instantiation are NOT
claimed. Note: the trig statement as delegated is FALSE at
P = 0 (cos 0 = 1, -cos 0 = -1), so 0 < P is required.
Draft lean-e 2026-12-18. -/

open Finset

/-- Finite-hazard survival function `S(t) = prod_{j<t} (1-h_j)`. -/
def surv (h : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ j ∈ range t, (1 - h j)

theorem surv_add (h : ℕ → ℝ) (t s : ℕ) :
    surv h (t + s)
      = surv h t * ∏ j ∈ range s, (1 - h (t + j)) := by
  unfold surv
  rw [prod_range_add]

theorem surv_nonneg {h : ℕ → ℝ} {t : ℕ}
    (hh : ∀ j, j < t → h j ≤ 1) : 0 ≤ surv h t := by
  unfold surv
  exact prod_nonneg fun j hj =>
    sub_nonneg.mpr (hh j (mem_range.mp hj))


theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_le_mul (h1 a (mem_insert_self a s))
      (ih (fun i hi => h0 i (mem_insert_of_mem hi))
        (fun i hi => h1 i (mem_insert_of_mem hi)))
      (prod_nonneg fun i hi => h0 i (mem_insert_of_mem hi))
      (le_trans (h0 a (mem_insert_self a s))
        (h1 a (mem_insert_self a s)))

/-- IFR: nondecreasing hazards give `S(t+s) ≤ S(t) * S(s)`. -/
theorem surv_ifr {h : ℕ → ℝ} {t s : ℕ}
    (hh : ∀ j, j < t + s → 0 ≤ h j ∧ h j ≤ 1)
    (hmono : ∀ i j, i ≤ j → j < t + s → h i ≤ h j) :
    surv h (t + s) ≤ surv h t * surv h s := by
  rw [surv_add]
  apply mul_le_mul_of_nonneg_left _ _
  · unfold surv
    apply prod_le_prod_nonneg
    · intro j hj
      have hjs : j < s := mem_range.mp hj
      exact sub_nonneg.mpr (hh (t + j) (by omega)).2
    · intro j hj
      have hjs : j < s := mem_range.mp hj
      have hle : h j ≤ h (t + j) :=
        hmono j (t + j) (by omega) (by omega)
      linarith
  · exact surv_nonneg fun j hj =>
      (hh j (by omega)).2

/-- DFR: nonincreasing hazards give `S(t+s) ≥ S(t) * S(s)`. -/
theorem surv_dfr {h : ℕ → ℝ} {t s : ℕ}
    (hh : ∀ j, j < t + s → 0 ≤ h j ∧ h j ≤ 1)
    (hmono : ∀ i j, i ≤ j → j < t + s → h j ≤ h i) :
    surv h t * surv h s ≤ surv h (t + s) := by
  rw [surv_add]
  apply mul_le_mul_of_nonneg_left _ _
  · unfold surv
    apply prod_le_prod_nonneg
    · intro j hj
      have hjs : j < s := mem_range.mp hj
      exact sub_nonneg.mpr (hh j (by omega)).2
    · intro j hj
      have hjs : j < s := mem_range.mp hj
      have hle : h (t + j) ≤ h j :=
        hmono j (t + j) (by omega) (by omega)
      linarith
  · exact surv_nonneg fun j hj =>
      (hh j (by omega)).2

/-- Pointwise NA/KM gap: `x + x^2/2 ≤ -log (1-x)` on `[0,1)`,
from the first two terms of the log power series. -/
theorem add_half_sq_le_neg_log_one_sub {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x + x ^ 2 / 2 ≤ -Real.log (1 - x) := by
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one
    (x := x) (abs_lt.mpr ⟨by linarith, hx1⟩)
  have hle : ∑ i ∈ range 2, x ^ (i + 1) / ((i : ℝ) + 1)
      ≤ -Real.log (1 - x) := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum (range 2) fun i _ =>
      div_nonneg (pow_nonneg hx0 _) (by positivity)
  norm_num [sum_range_succ] at hle
  linarith

/-- NA/KM: `prod (1-x_i) ≤ exp (-sum x_i)`. -/
theorem prod_one_sub_le_exp_neg_sum {ι : Type*}
    (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i < 1) :
    ∏ i ∈ s, (1 - x i) ≤ Real.exp (-∑ i ∈ s, x i) := by
  have hprod : ∏ i ∈ s, (1 - x i)
      ≤ ∏ i ∈ s, Real.exp (-x i) := by
    apply prod_le_prod_nonneg
    · intro i hi
      linarith [(hx i hi).2]
    · intro i hi
      have h := Real.add_one_le_exp (-x i)
      linarith
  refine le_trans hprod (le_of_eq ?_)
  rw [← Real.exp_sum]
  congr 1
  rw [sum_neg_distrib]

/-- NA/KM gap: `-log prod (1-x_i) - sum x_i ≥ (sum x_i^2)/2`. -/
theorem neg_log_prod_one_sub_gap {ι : Type*}
    (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i < 1) :
    (∑ i ∈ s, x i ^ 2) / 2
      ≤ -Real.log (∏ i ∈ s, (1 - x i)) - ∑ i ∈ s, x i := by
  have hlog : Real.log (∏ i ∈ s, (1 - x i))
      = ∑ i ∈ s, Real.log (1 - x i) :=
    Real.log_prod fun i hi =>
      sub_ne_zero.mpr (ne_of_gt (by linarith [(hx i hi).2]))
  have hsum : ∑ i ∈ s, (x i + x i ^ 2 / 2)
      ≤ ∑ i ∈ s, -Real.log (1 - x i) :=
    sum_le_sum fun i hi =>
      add_half_sq_le_neg_log_one_sub (hx i hi).1 (hx i hi).2
  rw [sum_add_distrib, ← sum_div] at hsum
  rw [hlog, ← sum_neg_distrib]
  linarith

/-- Antithetic harmonic: shifting by half a period flips the
first harmonic and preserves the second. Requires `0 < P`;
the statement is false at `P = 0`. -/
theorem cos_antithetic {P j : ℕ} (hP : 0 < P)
    (hEven : Even P) :
    Real.cos (2 * Real.pi * (j + P / 2) / P)
      = -Real.cos (2 * Real.pi * j / P)
    ∧ Real.cos (4 * Real.pi * (j + P / 2) / P)
      = Real.cos (4 * Real.pi * j / P) := by
  have hPr : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have e1 : 2 * Real.pi * ((j : ℝ) + (P : ℝ) / 2) / P
      = 2 * Real.pi * j / P + Real.pi := by
    field_simp
    try ring
  have e2 : 4 * Real.pi * ((j : ℝ) + (P : ℝ) / 2) / P
      = 4 * Real.pi * j / P + 2 * Real.pi := by
    field_simp
    try ring
  constructor
  · rw [e1, Real.cos_add_pi]
  · rw [e2, Real.cos_add_two_pi]
