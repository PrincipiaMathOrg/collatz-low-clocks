import Mathlib

/-!
# A weighted reciprocal criterion for shortcut cycles

The pressure estimate on the mean of m/x is a separate mathematical input.
Here we prove the conversion to a gap in the two real logarithms.
-/

namespace CollatzConjecture.ReciprocalCycle
open Finset
noncomputable section

def potential (x : ℝ) : ℝ := Real.log x + 1 / (4*x)

theorem step {x y b : ℝ} (hx : 0 < x)
    (h : (b = 0 ∧ y = x / 2) ∨ (b = 1 ∧ y = (3*x+1) / 2)) :
    Real.log 2 - b * Real.log 3 ≤
    1 / (4*x) - (potential y - potential x) := by
  unfold potential
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Real.log_div hx.ne' (by norm_num)]
    have heq : 1 / (4 * (x / 2)) = 2 * (1 / (4*x)) := by field_simp
    linarith
  · have h3 : (0:ℝ) < 3*x := by positivity
    have ha : (0:ℝ) < 3*x+1 := by positivity
    have hg := Real.log_le_sub_one_of_pos (show 0 < (3*x+1)/(3*x) by positivity)
    rw [Real.log_div ha.ne' h3.ne', Real.log_mul (by norm_num) hx.ne'] at hg
    rw [Real.log_div ha.ne' (by norm_num)]
    have heq : (3*x+1)/(3*x) - 1 = 1 / (3*x) := by field_simp; ring
    have hle : 1 / (4 * ((3*x+1) / 2)) ≤ 1 / (6*x) := by
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hid : 1 / (3*x) + 1 / (6*x) = 2 * (1 / (4*x)) := by field_simp; ring
    linarith

theorem reciprocal_gap {P : ℕ} {x b : ℕ → ℝ}
    (hx : ∀ i < P, 0 < x i)
    (h : ∀ i < P, (b i = 0 ∧ x (i+1) = x i / 2) ∨
      (b i = 1 ∧ x (i+1) = (3*x i+1) / 2))
    (hclosed : x P = x 0) :
    (P:ℝ) * Real.log 2 - (∑ i ∈ range P, b i) * Real.log 3 ≤
      ∑ i ∈ range P, 1 / (4*x i) := by
  have hs := sum_le_sum (s := range P)
    (fun i hi => step (hx i (mem_range.mp hi)) (h i (mem_range.mp hi)))
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul,
      sum_sub_distrib, sum_range_sub (fun i => potential (x i)), hclosed,
      sub_self, sub_zero] at hs
  exact hs

/-- Convert the weighted bound into m times the logarithmic gap < 0.198 k. -/
theorem gap_198 {P : ℕ} {x b : ℕ → ℝ} {m k : ℝ}
    (hx : ∀ i < P, 0 < x i)
    (h : ∀ i < P, (b i = 0 ∧ x (i+1) = x i / 2) ∨
      (b i = 1 ∧ x (i+1) = (3*x i+1) / 2))
    (hclosed : x P = x 0)
    (hk : k = ∑ i ∈ range P, b i) (hkpos : 0 < k) (hm : 1000 ≤ m)
    (hmean : (∑ i ∈ range P, m / x i) ≤ 499 / 1000 * (P:ℝ)) :
    m * ((P:ℝ) * Real.log 2 - k * Real.log 3) < 198 / 1000 * k := by
  have hrec := reciprocal_gap hx h hclosed
  rw [← hk] at hrec
  have hm0 : 0 < m := by linarith
  have hs : m * (∑ i ∈ range P, 1 / (4*x i)) =
      (∑ i ∈ range P, m / x i) / 4 := by
    rw [mul_sum, sum_div]
    exact sum_congr rfl (fun i _ => by ring)
  have hmg := mul_le_mul_of_nonneg_left hrec hm0.le
  rw [hs] at hmg
  have hl : (41:ℝ) * Real.log 3 < 65 * Real.log 2 := by
    have hlog := Real.log_lt_log (by positivity : (0:ℝ) < 3^41)
      (by norm_num : (3:ℝ)^41 < 2^65)
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog
    exact hlog
  have hl2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at hc
    linarith
  by_contra! hbad
  have hp : 1587/1000*k ≤ (P:ℝ) := by linarith
  have ht := mul_le_mul_of_nonneg_left hl2
    (show 0 ≤ 41*(P:ℝ) - 65*k by linarith)
  have hg : 1/2000 * (P:ℝ) ≤ (P:ℝ) * Real.log 2 - k * Real.log 3 := by
    linarith [mul_lt_mul_of_pos_left hl hkpos]
  have hP : (0:ℝ) < P := by linarith
  linarith [mul_le_mul hm hg (by positivity) hm0.le]

/-- The scale of the gap in the rational approximation to log₂ 3. -/
theorem two_sevenths {P : ℕ} {x b : ℕ → ℝ} {m k : ℝ}
    (hx : ∀ i < P, 0 < x i)
    (h : ∀ i < P, (b i = 0 ∧ x (i+1) = x i / 2) ∨
      (b i = 1 ∧ x (i+1) = (3*x i+1) / 2))
    (hclosed : x P = x 0)
    (hk : k = ∑ i ∈ range P, b i) (hkpos : 0 < k) (hm : 1000 ≤ m)
    (hmean : (∑ i ∈ range P, m / x i) ≤ 499 / 1000 * (P:ℝ)) :
    m * ((P:ℝ) / k - Real.log 3 / Real.log 2) < 2 / 7 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap := gap_198 hx h hclosed hk hkpos hm hmean
  rw [← mul_lt_mul_iff_left₀ (mul_pos hkpos hl)]
  have heq : m * ((P:ℝ) / k - Real.log 3 / Real.log 2) * (k * Real.log 2) =
      m * ((P:ℝ) * Real.log 2 - k * Real.log 3) := by
    field_simp
  rw [heq]
  linarith [mul_lt_mul_of_pos_left Real.log_two_gt_d9 hkpos]

#print axioms two_sevenths
#print axioms reciprocal_gap
#print axioms gap_198
end
end CollatzConjecture.ReciprocalCycle
