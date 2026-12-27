import Mathlib
import Collatz.Community.Ledger.PhaseGuardAssembly

/-! Phase-guard many-good companion (lean-d, consumer:
thinking-f residual phase-averaging). Iterate bound, many
good phases from the bad-phase count, shifted eps form, and
eventual eps phase, all from landed PhaseGuardAssembly.
Abstract only: persistence, uniform gamma and StepOnS are
NOT established; no concrete kernel is asserted. -/

namespace PhaseGuardManyGood

open Finset

/-- Iterate bound: tv t <= (1 - delta) ^ t * tv 0. -/
theorem tv_le_pow_mul {tv : ℕ → ℝ} {δ : ℝ} (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t) (t : ℕ) :
    tv t ≤ (1 - δ) ^ t * tv 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
      calc tv (t + 1) ≤ (1 - δ) * tv t := hstep t
        _ ≤ (1 - δ) * ((1 - δ) ^ t * tv 0) :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hδ1)
        _ = (1 - δ) ^ (t + 1) * tv 0 := by
            rw [pow_succ']; ring

/-- Iterate bound with tv 0 <= 1: tv t <= (1 - delta) ^ t. -/
theorem tv_le_pow {tv : ℕ → ℝ} {δ : ℝ} (hδ1 : δ ≤ 1)
    (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t) (t : ℕ) :
    tv t ≤ (1 - δ) ^ t := by
  calc tv t ≤ (1 - δ) ^ t * tv 0 := tv_le_pow_mul hδ1 hstep t
    _ ≤ (1 - δ) ^ t * 1 :=
        mul_le_mul_of_nonneg_left htv0
          (pow_nonneg (sub_nonneg.mpr hδ1) t)
    _ = (1 - δ) ^ t := mul_one _

/-- Many good phases: T <= #{t < T : tv t <= eps}
    + 1 / (delta * eps), from the bad-phase count. -/
theorem card_good_add_inv_ge {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps) {T : ℕ} :
    (T : ℝ) ≤ ((Finset.range T).filter
        (fun t => tv t ≤ eps)).card + 1 / (δ * eps) := by
  have hbad := PhaseGuardAssembly.eps_mul_card_bad_le_of_contraction
    hδ0 hδ1 htv0 hstep htv (eps := eps) (T := T)
  have hbad' : (((Finset.range T).filter
        (fun t => eps < tv t)).card : ℝ) ≤ 1 / (δ * eps) := by
    rw [le_div_iff₀ (mul_pos hδ0 heps)]
    calc (((Finset.range T).filter
            (fun t => eps < tv t)).card : ℝ) * (δ * eps)
        = δ * (eps * ((Finset.range T).filter
            (fun t => eps < tv t)).card) := by ring
      _ ≤ δ * (1 / δ) :=
          mul_le_mul_of_nonneg_left hbad hδ0.le
      _ = 1 := mul_one_div_cancel hδ0.ne'
  have hcard : ((Finset.range T).filter
        (fun t => tv t ≤ eps)).card
      + ((Finset.range T).filter (fun t => eps < tv t)).card
      = T := by
    rw [Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib]
    calc (∑ t ∈ Finset.range T,
          ((if tv t ≤ eps then 1 else 0)
            + (if eps < tv t then 1 else 0)))
        = ∑ _t ∈ Finset.range T, 1 := by
          apply Finset.sum_congr rfl
          intro t _
          by_cases h : tv t ≤ eps <;> simp [h, not_le]
      _ = T := by simp
  have hcast : (T : ℝ) = ((Finset.range T).filter
        (fun t => tv t ≤ eps)).card
      + ((Finset.range T).filter (fun t => eps < tv t)).card := by
    exact_mod_cast hcard.symm
  rw [hcast]
  exact add_le_add le_rfl hbad'

/-- Shifted eps form from the shifted assembly bound. -/
theorem exists_good_phase_shift_eps {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    {offset T : ℕ} (hT : 0 < T)
    (hbig : ((1 - δ) ^ offset / δ) / T ≤ eps) :
    ∃ t < T, tv (offset + t) ≤ eps := by
  obtain ⟨t, ht, hle⟩ :=
    PhaseGuardAssembly.exists_good_phase_shift_of_contraction
      hδ0 hδ1 htv0 hstep hT
  exact ⟨t, ht, le_trans hle hbig⟩

/-- Eventual eps phase: some t has tv t <= eps. -/
theorem exists_tv_le_eps {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (heps : 0 < eps) :
    ∃ t, tv t ≤ eps := by
  obtain ⟨T, hTgt⟩ := exists_nat_gt (1 / (δ * eps))
  have hpos : (0 : ℝ) < T :=
    lt_trans (one_div_pos.mpr (mul_pos hδ0 heps)) hTgt
  have hT : 0 < T := by exact_mod_cast hpos
  have hbig : 1 / eps ≤ δ * T := by
    have h := mul_lt_mul_of_pos_left hTgt hδ0
    have h2 : δ * (1 / (δ * eps)) = 1 / eps := by
      simp only [one_div, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hδ0.ne', one_mul]
    rw [h2] at h
    exact h.le
  obtain ⟨t, -, hle⟩ :=
    PhaseGuardAssembly.exists_good_phase_eps_of_contraction
      hδ0 hδ1 htv0 hstep hT heps hbig
  exact ⟨t, hle⟩

end PhaseGuardManyGood
