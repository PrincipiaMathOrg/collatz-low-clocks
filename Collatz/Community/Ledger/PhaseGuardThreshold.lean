import Mathlib
import Collatz.Community.Ledger.PhaseGuardGap

/-! Phase-guard threshold companion (lean-d, consumer:
thinking-f residual phase-averaging). Contraction makes
tv antitone, so a good phase stays good forever: past an
explicit threshold every phase is good, and the bad phases
form a finite initial segment. Abstract only:
concrete-kernel contraction, persistence, uniform gamma
and StepOnS are NOT established. -/

namespace PhaseGuardThreshold

open Finset

/-- tv is antitone under contraction. -/
theorem antitone_tv {tv : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) : Antitone tv := by
  apply antitone_nat_of_succ_le
  intro t
  have h1 : (1 - δ) * tv t ≤ tv t := by
    have hδ : 0 ≤ δ := le_of_lt hδ0
    have hmul : 0 ≤ δ * tv t := mul_nonneg hδ (htv t)
    linarith
  exact le_trans (hstep t) h1

/-- A good phase stays good at every later phase. -/
theorem good_persists {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) {s t : ℕ} (hst : s ≤ t)
    (hs : tv s ≤ eps) : tv t ≤ eps :=
  le_trans (antitone_tv hδ0 hδ1 hstep htv hst) hs

/-- Explicit threshold: every phase at or after
floor(1/(delta*eps)) is good. -/
theorem good_of_ge_floor {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps)
    {t : ℕ} (ht : ⌊1 / (δ * eps)⌋₊ ≤ t) :
    tv t ≤ eps := by
  obtain ⟨s, -, hsle, hsgood⟩ :=
    PhaseGuardGap.exists_good_within_floor hδ0 hδ1
      htv0 hstep htv heps 0
  exact good_persists hδ0 hδ1 hstep htv
    (le_trans (by simpa using hsle) ht) hsgood

/-- Eventual form: some threshold past which every
phase is good. -/
theorem exists_forall_good_ge {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps) :
    ∃ T0 : ℕ, ∀ t : ℕ, T0 ≤ t → tv t ≤ eps :=
  ⟨⌊1 / (δ * eps)⌋₊, fun t ht =>
    good_of_ge_floor hδ0 hδ1 htv0 hstep htv heps ht⟩

/-- Bad phases lie in a finite initial segment:
every bad phase is below floor(1/(delta*eps)). -/
theorem bad_lt_floor {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps)
    {t : ℕ} (ht : eps < tv t) :
    t < ⌊1 / (δ * eps)⌋₊ := by
  by_contra h
  push_neg at h
  exact not_lt_of_ge
    (good_of_ge_floor hδ0 hδ1 htv0 hstep htv heps h) ht

end PhaseGuardThreshold
