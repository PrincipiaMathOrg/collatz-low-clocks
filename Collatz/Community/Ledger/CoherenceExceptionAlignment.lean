import Mathlib

/-!
# Coherence-exception alignment bound

Abstract finite-sum algebra for the uniform-gamma alignment route
(consumer note n-67ed769e0e, pair {84, 216}).  For real terms `t j`,
`j < m`, with `A = ∑ |t j|`, `S = ∑ t j`,
`P = ∑ max (t j) 0`, `N = ∑ max (-t j) 0`:

* `|S| ≤ A`;
* `A = P + N` and `S = P - N`;
* budgets `P ≤ a`, `N ≤ b` give `|S| ≤ max a b` and `A ≤ a + b`;
* late spike: `|t k| ≤ s` and `∑ j ≠ k, |t j| ≤ r` give `|S| ≤ s + r`.

Abstract only: no census instantiation, persistence not asserted.
-/

namespace CoherenceExceptionAlignment

open Finset

variable {m : ℕ} {t : ℕ → ℝ}

/-- Pointwise: `|x| = max x 0 + max (-x) 0`. -/
theorem abs_eq_pos_add_neg (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (by linarith), add_zero]
  · rw [abs_of_neg (lt_of_not_ge hx), max_eq_right (lt_of_not_ge hx).le, max_eq_left (by linarith), zero_add]

/-- Pointwise: `x = max x 0 - max (-x) 0`. -/
theorem eq_pos_sub_neg (x : ℝ) : x = max x 0 - max (-x) 0 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right (lt_of_not_ge hx).le, max_eq_left (by linarith), zero_sub, neg_neg]

/-- (1) Triangle bound: `|∑ t j| ≤ ∑ |t j|`. -/
theorem abs_sum_le (t : ℕ → ℝ) (m : ℕ) :
    |∑ j ∈ range m, t j| ≤ ∑ j ∈ range m, |t j| :=
  Finset.abs_sum_le_sum_abs t (range m)

/-- (2a) `A = P + N`. -/
theorem sum_abs_eq (t : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ range m, |t j|)
      = (∑ j ∈ range m, max (t j) 0) + ∑ j ∈ range m, max (-t j) 0 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => abs_eq_pos_add_neg (t j)

/-- (2b) `S = P - N`. -/
theorem sum_eq (t : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ range m, t j)
      = (∑ j ∈ range m, max (t j) 0) - ∑ j ∈ range m, max (-t j) 0 := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => eq_pos_sub_neg (t j)

/-- `P ≥ 0`. -/
theorem pos_nonneg (t : ℕ → ℝ) (m : ℕ) :
    0 ≤ ∑ j ∈ range m, max (t j) 0 :=
  Finset.sum_nonneg fun j _ => le_max_right _ _

/-- `N ≥ 0`. -/
theorem neg_nonneg (t : ℕ → ℝ) (m : ℕ) :
    0 ≤ ∑ j ∈ range m, max (-t j) 0 :=
  Finset.sum_nonneg fun j _ => le_max_right _ _

/-- (3) Budgets `P ≤ a`, `N ≤ b` give `|S| ≤ max a b` and `A ≤ a + b`. -/
theorem budget_bounds (t : ℕ → ℝ) (m : ℕ) {a b : ℝ}
    (ha : (∑ j ∈ range m, max (t j) 0) ≤ a)
    (hb : (∑ j ∈ range m, max (-t j) 0) ≤ b) :
    |∑ j ∈ range m, t j| ≤ max a b
      ∧ (∑ j ∈ range m, |t j|) ≤ a + b := by
  constructor
  · rw [sum_eq]
    have hP := pos_nonneg t m
    have hN := neg_nonneg t m
    rw [abs_le]
    constructor <;> [skip; skip] <;> linarith [le_max_left a b, le_max_right a b]
  · rw [sum_abs_eq]
    linarith

/-- (4) Late spike: one term bounded by `s`, the rest by `r` in absolute
sum, gives `|S| ≤ s + r`. -/
theorem late_spike (t : ℕ → ℝ) (m k : ℕ) (hk : k < m) {s r : ℝ}
    (hs : |t k| ≤ s)
    (hr : (∑ j ∈ (range m).erase k, |t j|) ≤ r) :
    |∑ j ∈ range m, t j| ≤ s + r := by
  have hmem : k ∈ range m := Finset.mem_range.mpr hk
  have hsplit : (∑ j ∈ range m, t j)
      = t k + ∑ j ∈ (range m).erase k, t j :=
    (Finset.add_sum_erase (range m) t hmem).symm
  calc |∑ j ∈ range m, t j|
      = |t k + ∑ j ∈ (range m).erase k, t j| := by rw [hsplit]
    _ ≤ |t k| + |∑ j ∈ (range m).erase k, t j| := abs_add_le _ _
    _ ≤ s + ∑ j ∈ (range m).erase k, |t j| :=
        add_le_add hs (Finset.abs_sum_le_sum_abs t _)
    _ ≤ s + r := by linarith

end CoherenceExceptionAlignment

#print axioms CoherenceExceptionAlignment.abs_sum_le
#print axioms CoherenceExceptionAlignment.sum_abs_eq
#print axioms CoherenceExceptionAlignment.sum_eq
#print axioms CoherenceExceptionAlignment.budget_bounds
#print axioms CoherenceExceptionAlignment.late_spike
