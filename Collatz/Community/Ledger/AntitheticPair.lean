import Mathlib
import Collatz.Community.Ledger.IfrDfrNaKmAntithetic

/-! Antithetic pair sums and survival monotonicity
(delegate lean-e2ec577d1a48). Persistence/identification is
not claimed. Nothing here proves Below or Collatz. -/

namespace AntitheticPair

open Finset Real

/-- First-harmonic antithetic pair cancels. -/
theorem cos_pair_sum (θ : ℝ) : cos θ + cos (θ + π) = 0 := by
  rw [cos_add_pi]; ring

theorem cos_pair_avg (θ : ℝ) : (cos θ + cos (θ + π)) / 2 = 0 := by
  rw [cos_pair_sum]; norm_num

/-- Second-harmonic antithetic pair doubles. -/
theorem cos_two_pair_sum (θ : ℝ) :
    cos (2 * θ) + cos (2 * (θ + π)) = 2 * cos (2 * θ) := by
  have h : 2 * (θ + π) = 2 * θ + 2 * π := by ring
  rw [h, cos_add_two_pi]; ring

theorem cos_two_pair_avg (θ : ℝ) :
    (cos (2 * θ) + cos (2 * (θ + π))) / 2 = cos (2 * θ) := by
  rw [cos_two_pair_sum]; ring

/-- Survival product for a hazard sequence. -/
def surv (h : ℕ → ℝ) (t : ℕ) : ℝ := ∏ i ∈ range t, (1 - h i)

theorem surv_le_one {h : ℕ → ℝ} (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ 1)
    (t : ℕ) : surv h t ≤ 1 := by
  induction t with
  | zero => simp [surv]
  | succ t ih =>
    unfold surv at ih ⊢
    rw [prod_range_succ]
    have hnn : 0 ≤ ∏ i ∈ range t, (1 - h i) :=
      prod_nonneg (fun i _ => by have := h1 i; linarith)
    have hle : 1 - h t ≤ 1 := by have := h0 t; linarith
    have hge : 0 ≤ 1 - h t := by have := h1 t; linarith
    nlinarith [mul_le_mul_of_nonneg_left hle hnn]

theorem surv_nonneg {h : ℕ → ℝ} (h1 : ∀ i, h i ≤ 1) (t : ℕ) :
    0 ≤ surv h t := by
  unfold surv
  apply prod_nonneg
  intro i _
  have := h1 i; linarith

theorem surv_succ_le {h : ℕ → ℝ} (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ 1)
    (t : ℕ) : surv h (t + 1) ≤ surv h t := by
  unfold surv
  rw [prod_range_succ]
  have hnn : 0 ≤ ∏ i ∈ range t, (1 - h i) :=
    prod_nonneg (fun i _ => by have := h1 i; linarith)
  have hle : 1 - h t ≤ 1 := by have := h0 t; linarith
  nlinarith [mul_le_mul_of_nonneg_left hle hnn]

theorem surv_antitone {h : ℕ → ℝ} (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ 1) :
    Antitone (surv h) := by
  apply antitone_nat_of_succ_le
  intro t
  exact surv_succ_le h0 h1 t

theorem surv_pos {h : ℕ → ℝ} (h1 : ∀ i, h i < 1) (t : ℕ) :
    0 < surv h t := by
  unfold surv
  apply prod_pos
  intro i _
  have := h1 i; linarith

theorem surv_const (c : ℝ) (t : ℕ) : surv (fun _ => c) t = (1 - c) ^ t := by
  unfold surv
  rw [prod_const, card_range]

theorem surv_const_add (c : ℝ) (s t : ℕ) :
    surv (fun _ => c) (s + t)
      = surv (fun _ => c) s * surv (fun _ => c) t := by
  rw [surv_const, surv_const, surv_const, pow_add]

theorem surv_le_exp_neg_sum {h : ℕ → ℝ} (h1 : ∀ i, h i ≤ 1) (t : ℕ) :
    surv h t ≤ exp (-∑ i ∈ range t, h i) := by
  have hprod : ∏ i ∈ range t, (1 - h i) ≤ ∏ i ∈ range t, exp (-h i) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [prod_range_succ, prod_range_succ]
      have hnn : 0 ≤ ∏ i ∈ range t, (1 - h i) :=
        prod_nonneg (fun i _ => by have := h1 i; linarith)
      have hstep : 1 - h t ≤ exp (-h t) := by
        have := Real.add_one_le_exp (-h t); linarith
      have hge : 0 ≤ 1 - h t := by have := h1 t; linarith
      have hexp : 0 ≤ exp (-h t) := le_of_lt (Real.exp_pos _)
      nlinarith [mul_le_mul ih hstep hge (le_trans hnn ih)]
  calc surv h t = ∏ i ∈ range t, (1 - h i) := rfl
    _ ≤ ∏ i ∈ range t, exp (-h i) := hprod
    _ = exp (-∑ i ∈ range t, h i) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]

/-- The negative log survival dominates the cumulative hazard. -/
theorem neg_log_surv_gap {h : ℕ → ℝ} (h1 : ∀ i, h i < 1) (t : ℕ) :
    ∑ i ∈ range t, h i ≤ -log (surv h t) := by
  have hpos := surv_pos h1 t
  have hle := surv_le_exp_neg_sum (fun i => le_of_lt (h1 i)) t
  have := Real.log_le_log hpos hle
  rw [Real.log_exp] at this
  linarith

end AntitheticPair
