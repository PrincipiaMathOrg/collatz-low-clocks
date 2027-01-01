import Mathlib
import Collatz.Community.Ledger.PhaseGuardAveraging
import Collatz.Community.Ledger.PhaseGuardGoodPhase

/-! Phase-guard assembly (lean-d bridge between landed
PhaseGuardAveraging e9a313d9 and PhaseGuardGoodPhase).
Abstract only: per-step TV contraction hypotheses feed the
averaging sum bound, which feeds good-phase selection, the
eps form, the shifted form, and the bad-phase count, in one
statement each. Consumer: thinking-f residual phase-averaging.
Persistence, uniform gamma and StepOnS are NOT established;
no concrete kernel is asserted. -/

namespace PhaseGuardAssembly

open Finset

/-- Assembly, good phase: contraction hypotheses give some
t < T with tv t <= 1 / (delta * T). -/
theorem exists_good_phase_of_contraction {tv : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    {T : ℕ} (hT : 0 < T) :
    ∃ t < T, tv t ≤ 1 / (δ * T) := by
  have hsum : ∑ t ∈ Finset.range T, tv t ≤ 1 / δ := by
    have h := PhaseGuardAveraging.sum_tv_shift_le hδ0 hδ1 htv0 hstep 0 T
    simpa using h
  exact PhaseGuardGoodPhase.exists_good_phase hδ0 hT hsum

/-- Assembly, eps form: contraction plus delta * T >= 1 / eps
gives some t < T with tv t <= eps. -/
theorem exists_good_phase_eps_of_contraction {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    {T : ℕ} (hT : 0 < T) (heps : 0 < eps)
    (hbig : 1 / eps ≤ δ * T) :
    ∃ t < T, tv t ≤ eps := by
  have hsum : ∑ t ∈ Finset.range T, tv t ≤ 1 / δ := by
    have h := PhaseGuardAveraging.sum_tv_shift_le hδ0 hδ1 htv0 hstep 0 T
    simpa using h
  exact PhaseGuardGoodPhase.exists_good_phase_eps hδ0 hT heps hsum hbig

/-- Assembly, shifted form: contraction gives some t < T with
tv (offset + t) <= ((1 - delta) ^ offset / delta) / T. -/
theorem exists_good_phase_shift_of_contraction {tv : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    {offset T : ℕ} (hT : 0 < T) :
    ∃ t < T, tv (offset + t) ≤ ((1 - δ) ^ offset / δ) / T :=
  PhaseGuardGoodPhase.exists_good_phase_shift hT
    (PhaseGuardAveraging.sum_tv_shift_le hδ0 hδ1 htv0 hstep offset T)

/-- Assembly, bad-phase count: contraction plus nonnegativity
gives eps * #{t < T : eps < tv t} <= 1 / delta. -/
theorem eps_mul_card_bad_le_of_contraction {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) {T : ℕ} :
    eps * ((Finset.range T).filter (fun t => eps < tv t)).card
      ≤ 1 / δ := by
  have hsum : ∑ t ∈ Finset.range T, tv t ≤ 1 / δ := by
    have h := PhaseGuardAveraging.sum_tv_shift_le hδ0 hδ1 htv0 hstep 0 T
    simpa using h
  exact PhaseGuardGoodPhase.eps_mul_card_bad_le htv hsum

end PhaseGuardAssembly
