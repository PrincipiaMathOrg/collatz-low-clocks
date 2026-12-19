import Mathlib

/- Survival window bounds (lean-a, lean-a844b41063d8 companion to HazardExtraction lean-3a120c01539b). Combines hazard extraction with product floors in one
self-contained file. Abstract algebra only: persistence, exit0 and
gamma are NOT established here. -/

namespace SurvivalWindowBounds

/-- Union-bound floor: if one-step hazards are at most `h i` with
`0 <= h i <= 1`, window survival is at least `1 - sum h`. -/
theorem survival_ratio_ge_one_sub_sum (S : ℕ → ℝ) (h : ℕ → ℝ) (n : ℕ)
    (hpos : ∀ i, 0 < S i)
    (hhaz : ∀ i, i < n → 1 - S (i + 1) / S i ≤ h i)
    (hh0 : ∀ i, i < n → 0 ≤ h i)
    (hh1 : ∀ i, i < n → h i ≤ 1) :
    1 - ∑ i ∈ Finset.range n, h i ≤ S n / S 0 := by
  induction n with
  | zero => simp [div_self (ne_of_gt (hpos 0))]
  | succ n ih =>
    have ih' := ih (fun i hi => hhaz i (Nat.lt_succ_of_lt hi))
      (fun i hi => hh0 i (Nat.lt_succ_of_lt hi))
      (fun i hi => hh1 i (Nat.lt_succ_of_lt hi))
    have hratio : S (n + 1) / S 0 = (S n / S 0) * (S (n + 1) / S n) := by
      have hS0 : S 0 ≠ 0 := ne_of_gt (hpos 0)
      have hSn : S n ≠ 0 := ne_of_gt (hpos n)
      field_simp
    have hstep : 1 - h n ≤ S (n + 1) / S n := by
      have := hhaz n (Nat.lt_succ_self n); linarith
    have hfloor_nonneg : (0:ℝ) ≤ 1 - h n := by
      have := hh1 n (Nat.lt_succ_self n); linarith
    rw [Finset.sum_range_succ, hratio]
    have hprod : (1 - ∑ i ∈ Finset.range n, h i) * (1 - h n)
        ≤ (S n / S 0) * (S (n + 1) / S n) :=
      mul_le_mul ih' hstep hfloor_nonneg
        (le_of_lt (div_pos (hpos n) (hpos 0)))
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range n, h i :=
      Finset.sum_nonneg (fun i hi =>
        hh0 i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have hcross : 0 ≤ (∑ i ∈ Finset.range n, h i) * h n :=
      mul_nonneg hsum_nonneg (hh0 n (Nat.lt_succ_self n))
    have hexpand : 1 - (∑ i ∈ Finset.range n, h i + h n)
        ≤ (1 - ∑ i ∈ Finset.range n, h i) * (1 - h n) := by
      linarith [hcross]
    exact le_trans hexpand hprod

/-- Geometric floor: if every one-step hazard is at most `c <= 1`,
window survival is at least `(1 - c)^n`. -/
theorem survival_ratio_ge_pow (S : ℕ → ℝ) (c : ℝ) (n : ℕ)
    (hpos : ∀ i, 0 < S i) (hc : c ≤ 1)
    (hhaz : ∀ i, i < n → 1 - S (i + 1) / S i ≤ c) :
    (1 - c) ^ n ≤ S n / S 0 := by
  induction n with
  | zero => simp [div_self (ne_of_gt (hpos 0))]
  | succ n ih =>
    have ih' := ih (fun i hi => hhaz i (Nat.lt_succ_of_lt hi))
    have hratio : S (n + 1) / S 0 = (S n / S 0) * (S (n + 1) / S n) := by
      have hS0 : S 0 ≠ 0 := ne_of_gt (hpos 0)
      have hSn : S n ≠ 0 := ne_of_gt (hpos n)
      field_simp
    have hstep : 1 - c ≤ S (n + 1) / S n := by
      have := hhaz n (Nat.lt_succ_self n); linarith
    rw [pow_succ, hratio]
    exact mul_le_mul ih' hstep (by linarith)
      (le_of_lt (div_pos (hpos n) (hpos 0)))

/-- Exact instance: hazards at most 1/10 over 2 steps give survival
at least 4/5 by union floor and at least 81/100 geometrically. -/
theorem instances :
    (1:ℝ) - (1 / 10 + 1 / 10) = 4 / 5 ∧
    (1 - (1:ℝ) / 10) ^ 2 = 81 / 100 ∧ (81:ℝ) / 100 > 4 / 5 := by
  norm_num

#print axioms survival_ratio_ge_one_sub_sum
#print axioms survival_ratio_ge_pow
#print axioms instances

end SurvivalWindowBounds
