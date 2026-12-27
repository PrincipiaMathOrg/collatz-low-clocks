import Mathlib
import Collatz.Community.Ledger.PhaseGuardWindow

/-! Phase-guard gap companion (lean-d, consumer:
thinking-f residual phase-averaging). Good phases have
bounded gaps: from any offset a there is a good phase
within floor(1/(delta*eps)) steps, and the bad phases
form a finite set of size at most floor(1/(delta*eps)).
Abstract only: concrete-kernel contraction, persistence,
uniform gamma and StepOnS are NOT established. -/

namespace PhaseGuardGap

open Finset

/-- Bounded gap to a good phase: from any offset a,
some t with a <= t <= a + floor(1/(delta*eps)) is good. -/
theorem exists_good_within_floor {tv : ℕ → ℝ}
    {δ eps : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps) (a : ℕ) :
    ∃ t, a ≤ t ∧ t ≤ a + ⌊1 / (δ * eps)⌋₊
      ∧ tv t ≤ eps := by
  have hbig : 1 / (δ * eps)
      < ((⌊1 / (δ * eps)⌋₊ + 1 : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one (1 / (δ * eps))
    rw [Nat.cast_add, Nat.cast_one]
    exact h
  obtain ⟨t, hat, hlt, hgood⟩ :=
    PhaseGuardWindow.exists_good_in_window hδ0 hδ1
      htv0 hstep htv heps (a := a)
      (T := ⌊1 / (δ * eps)⌋₊ + 1) hbig
  exact ⟨t, hat, by omega, hgood⟩

/-- Bad-phase count below any bound, in floor form:
at most floor(1/(delta*eps)) phases below T are bad. -/
theorem card_bad_range_le_floor {tv : ℕ → ℝ}
    {δ eps : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps) (T : ℕ) :
    ((Finset.range T).filter
        (fun t => eps < tv t)).card
      ≤ ⌊1 / (δ * eps)⌋₊ := by
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    simp
  · have h := PhaseGuardWindow.card_bad_window_le
      hδ0 hδ1 htv0 hstep htv heps (a := 0) (T := T) hT
    rw [zero_add] at h
    have hIco : Finset.Ico 0 T = Finset.range T :=
      Nat.Ico_zero_eq_range T
    rw [hIco] at h
    exact Nat.le_floor h

/-- A good phase exists at or after any offset. -/
theorem exists_good_after {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps) (a : ℕ) :
    ∃ t, a ≤ t ∧ tv t ≤ eps := by
  obtain ⟨t, hat, -, hgood⟩ := exists_good_within_floor
    hδ0 hδ1 htv0 hstep htv heps a
  exact ⟨t, hat, hgood⟩

end PhaseGuardGap
