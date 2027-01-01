import Mathlib
import Collatz.Community.Ledger.PhaseGuardManyGood

/-! Phase-guard density companion (lean-d, consumer:
thinking-f residual phase-averaging). Good/bad phase
fractions and eventual good-phase density, from landed
PhaseGuardManyGood. Abstract only: concrete-kernel
contraction, persistence, uniform gamma and StepOnS are
NOT established; no concrete kernel is asserted. -/

namespace PhaseGuardDensity

open Finset

/-- Good-phase fraction: at least 1 - 1/(delta*eps*T)
of the first T phases are good. -/
theorem good_fraction_ge {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps) {T : ℕ}
    (hT : 0 < T) :
    1 - 1 / (δ * eps * T)
      ≤ ((Finset.range T).filter
          (fun t => tv t ≤ eps)).card / T := by
  have h := PhaseGuardManyGood.card_good_add_inv_ge
    hδ0 hδ1 htv0 hstep htv heps (T := T)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [le_div_iff₀ hT']
  have heq : (1 - 1 / (δ * eps * T)) * T
      = T - 1 / (δ * eps) := by
    field_simp
  rw [heq]
  linarith

/-- Bad-phase fraction: at most 1/(delta*eps*T) of the
first T phases are bad. -/
theorem bad_fraction_le {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps) {T : ℕ}
    (hT : 0 < T) :
    ((Finset.range T).filter
        (fun t => eps < tv t)).card / T
      ≤ 1 / (δ * eps * T) := by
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
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [div_le_iff₀ hT']
  have heq : 1 / (δ * eps * T) * T = 1 / (δ * eps) := by
    field_simp
  rw [heq]
  exact hbad'

/-- Once T exceeds 1/(delta*eps) there is a good phase
below T. -/
theorem exists_good_of_large {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps) {T : ℕ}
    (hbig : 1 / (δ * eps) < T) :
    ∃ t < T, tv t ≤ eps := by
  have h := PhaseGuardManyGood.card_good_add_inv_ge
    hδ0 hδ1 htv0 hstep htv heps (T := T)
  have hpos : (0 : ℝ) < ((Finset.range T).filter
      (fun t => tv t ≤ eps)).card := by linarith
  have hcard : 0 < ((Finset.range T).filter
      (fun t => tv t ≤ eps)).card := by exact_mod_cast hpos
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_filter, Finset.mem_range] at ht
  exact ⟨t, ht.1, ht.2⟩

/-- Eventual density: for every eta > 0, all large T
have good-phase fraction at least 1 - eta. -/
theorem eventually_good_fraction_ge {tv : ℕ → ℝ}
    {δ eps : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      1 - eta ≤ ((Finset.range T).filter
          (fun t => tv t ≤ eps)).card / T := by
  obtain ⟨T0, hT0⟩ := exists_nat_gt (1 / (δ * eps * eta))
  refine ⟨T0 + 1, fun T hT => ?_⟩
  have hTpos : 0 < T := by omega
  have hfrac := good_fraction_ge hδ0 hδ1 htv0 hstep htv
    heps hTpos (T := T)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hTpos
  have hge : (T0 : ℝ) ≤ T := by
    have : T0 ≤ T := by omega
    exact_mod_cast this
  have hsmall : 1 / (δ * eps * T) ≤ eta := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < δ * eps * T)]
    have h1 : 1 / (δ * eps * eta) < T :=
      lt_of_lt_of_le hT0 hge
    have h2 : (1 : ℝ) < (δ * eps * eta) * T := by
      rw [div_lt_iff₀ (by positivity :
        (0 : ℝ) < δ * eps * eta)] at h1
      linarith [h1]
    have h3 : (δ * eps * eta) * T = eta * (δ * eps * T) := by
      ring
    rw [h3] at h2
    linarith [h2]
  linarith

end PhaseGuardDensity
