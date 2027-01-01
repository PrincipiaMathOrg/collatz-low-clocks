import Mathlib
import Collatz.Community.Ledger.SparseHEndpointsOddsRenewal
import Collatz.Community.Ledger.AntitheticPair

/-! Sparse-H companions (delegate lean-b8357272fd22):
marginal odds, hazard interval, log bounds, renewal product.
Abstract algebra only; persistence is not established.
Nothing here proves Below or Collatz. -/

namespace SparseHCompanions

open Finset Real

/-- Exact marginal odds arithmetic: control `3/10`, treated
`14/33`, marginal odds ratio `98/57 < 2`. -/
theorem marginal_odds :
    ((14 / 33 : ℚ) / (1 - 14 / 33)) / ((3 / 10 : ℚ) / (1 - 3 / 10))
      = 98 / 57 ∧ (98 / 57 : ℚ) < 2 := by
  norm_num

/-- Product lower bound: `1 - H ≤ ∏ (1 - h i)` for hazards in
`[0,1]` (union bound form). -/
theorem one_sub_sum_le_prod {h : ℕ → ℝ} (h0 : ∀ i, 0 ≤ h i)
    (h1 : ∀ i, h i ≤ 1) (t : ℕ) :
    1 - ∑ i ∈ range t, h i ≤ ∏ i ∈ range t, (1 - h i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, prod_range_succ]
    have hnn : 0 ≤ ∏ i ∈ range t, (1 - h i) :=
      prod_nonneg (fun i _ => by have := h1 i; linarith)
    have hge : 0 ≤ 1 - h t := by have := h1 t; linarith
    have hsum_nn : 0 ≤ ∑ i ∈ range t, h i :=
      sum_nonneg (fun i _ => h0 i)
    nlinarith [mul_le_mul_of_nonneg_right ih hge, h0 t, hsum_nn]

/-- Hazard interval: `1 - exp(-H) ≤ 1 - ∏(1-h i) ≤ H`. -/
theorem hazard_interval {h : ℕ → ℝ} (h0 : ∀ i, 0 ≤ h i)
    (h1 : ∀ i, h i ≤ 1) (t : ℕ) :
    1 - exp (-∑ i ∈ range t, h i)
        ≤ 1 - ∏ i ∈ range t, (1 - h i)
      ∧ 1 - ∏ i ∈ range t, (1 - h i) ≤ ∑ i ∈ range t, h i := by
  constructor
  · have hle := AntitheticPair.surv_le_exp_neg_sum h1 t
    unfold AntitheticPair.surv at hle
    linarith
  · have := one_sub_sum_le_prod h0 h1 t
    linarith

/-- Cumulative hazard is below negative log survival. -/
theorem sum_le_neg_log_prod {h : ℕ → ℝ} (h1 : ∀ i, h i < 1) (t : ℕ) :
    ∑ i ∈ range t, h i ≤ -log (∏ i ∈ range t, (1 - h i)) := by
  have := AntitheticPair.neg_log_surv_gap h1 t
  unfold AntitheticPair.surv at this
  exact this

/-- Per-term log bound for hazards bounded by `q < 1`. -/
theorem neg_log_one_sub_le {x q : ℝ} (hx0 : 0 ≤ x) (hxq : x ≤ q)
    (hq : q < 1) : -log (1 - x) ≤ x / (1 - q) := by
  have h1x : (0 : ℝ) < 1 - x := by linarith
  have hlog : log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_inv] at hlog
  have hfrac : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    field_simp
    ring
  rw [hfrac] at hlog
  have hmono : x / (1 - x) ≤ x / (1 - q) := by
    apply div_le_div_of_nonneg_left hx0 (by linarith) (by linarith)
  linarith

/-- Negative log survival is at most `H / (1 - q)`. -/
theorem neg_log_prod_le {h : ℕ → ℝ} {q : ℝ} (h0 : ∀ i, 0 ≤ h i)
    (hq' : ∀ i, h i ≤ q) (hq : q < 1) (t : ℕ) :
    -log (∏ i ∈ range t, (1 - h i))
      ≤ (∑ i ∈ range t, h i) / (1 - q) := by
  have hpos : ∀ i ∈ range t, (0 : ℝ) < 1 - h i := by
    intro i _
    have := hq' i; linarith
  rw [Real.log_prod (fun i hi => ne_of_gt (hpos i hi))]
  rw [Finset.sum_div]
  have hsum : ∑ i ∈ range t, -log (1 - h i)
      ≤ ∑ i ∈ range t, h i / (1 - q) := by
    apply sum_le_sum
    intro i _
    exact neg_log_one_sub_le (h0 i) (hq' i) hq
  rw [Finset.sum_neg_distrib] at *
  linarith [hsum]

/-- Renewal product for constant duration. -/
theorem renewal_product {t : ℝ} (ht : t ≠ 0) : (1 / t) * t = 1 := by
  field_simp

end SparseHCompanions
