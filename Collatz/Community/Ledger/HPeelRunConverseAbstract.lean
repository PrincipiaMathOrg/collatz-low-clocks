import Mathlib

/-!
HPeelRun converse, abstract peel.

Companion to landed `HPeelRun`: under the explicit abstract
recurrence (each step `g = 1` increments `h`, or `g >= 2`
resets `h` to `1`, with `h >= 1`), maximal growth
`h (j+k) = h j + k` forces every `g` in the run to be `1`;
a bounded all-ones run gives the equality; strict shortfall
`h (j+k) < h j + k` forces a reset `g >= 2` in the run;
one-step corollaries included.  Standalone abstract form to
avoid import-chain timeouts; peel/`v2` identification is a
caller hypothesis.  Absorption is NOT asserted and SplitMu
Gamma is NOT Lean-established here.
-/

namespace CollatzConjecture.HPeelRunConverse

/-- Abstract peel recurrence hypotheses. -/
structure PeelRecurrence (g h : ℕ → ℕ) : Prop where
  step : ∀ i, g (i + 1) = 1 ∨ 2 ≤ g (i + 1)
  one : ∀ i, g (i + 1) = 1 → h (i + 1) = h i + 1
  reset : ∀ i, 2 ≤ g (i + 1) → h (i + 1) = 1
  pos : ∀ i, 1 ≤ h i

/-- Growth bound: `h` grows by at most one per index. -/
theorem h_le_add {g h : ℕ → ℕ} (hr : PeelRecurrence g h)
    (j : ℕ) : ∀ k, h (j + k) ≤ h j + k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hidx : j + (k + 1) = (j + k) + 1 := by omega
    rcases hr.step (j + k) with hg | hg
    · rw [hidx, hr.one _ hg]; omega
    · rw [hidx, hr.reset _ hg]
      have := hr.pos j; omega

/-- (2) Bounded all-ones run gives maximal growth equality. -/
theorem h_eq_of_run_one {g h : ℕ → ℕ} (hr : PeelRecurrence g h)
    (j : ℕ) : ∀ k, (∀ i, i < k → g (j + i + 1) = 1) →
      h (j + k) = h j + k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hall
    have hk := ih (fun i hi => hall i (by omega))
    have hg : g (j + k + 1) = 1 := hall k (by omega)
    have hidx : j + (k + 1) = (j + k) + 1 := by omega
    rw [hidx, hr.one _ hg, hk]; omega

/-- (1) Converse: maximal growth forces every `g` in the
run to be `1` (no reset can hide in a maximal run). -/
theorem run_one_of_h_eq {g h : ℕ → ℕ} (hr : PeelRecurrence g h) :
    ∀ k j, h (j + k) = h j + k →
      ∀ i, i < k → g (j + i + 1) = 1 := by
  intro k
  induction k with
  | zero => intro j _ i hi; omega
  | succ k ih =>
    intro j heq i hi
    have hidx : j + (k + 1) = (j + k) + 1 := by omega
    have hlast : g (j + k + 1) = 1 := by
      rcases hr.step (j + k) with hg | hg
      · exact hg
      · exfalso
        rw [hidx, hr.reset _ hg] at heq
        have := hr.pos j; omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · have hprev : h (j + k) = h j + k := by
        rw [hidx, hr.one _ hlast] at heq; omega
      exact ih j hprev i hi
    · subst hi; exact hlast

/-- (3) Strict shortfall forces a reset `g >= 2` in the run. -/
theorem exists_reset_of_h_lt {g h : ℕ → ℕ}
    (hr : PeelRecurrence g h) {j k : ℕ}
    (hlt : h (j + k) < h j + k) :
    ∃ i, i < k ∧ 2 ≤ g (j + i + 1) := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ i, i < k → g (j + i + 1) = 1 := by
    intro i hi
    rcases hr.step (j + i) with hg | hg
    · exact hg
    · have hlt2 := hcon i hi; omega
  rw [h_eq_of_run_one hr j k hall] at hlt
  exact lt_irrefl _ hlt

/-- (4) One-step corollaries. -/
theorem one_step {g h : ℕ → ℕ} (hr : PeelRecurrence g h)
    (j : ℕ) :
    (h (j + 1) = h j + 1 → g (j + 1) = 1) ∧
    (h (j + 1) < h j + 1 → 2 ≤ g (j + 1)) ∧
    (g (j + 1) = 1 → h (j + 1) = h j + 1) ∧
    (2 ≤ g (j + 1) → h (j + 1) = 1) := by
  refine ⟨fun heq => ?_, fun hlt => ?_, hr.one j, hr.reset j⟩
  · have := run_one_of_h_eq hr 1 j (by simpa using heq) 0 (by omega)
    simpa using this
  · obtain ⟨i, hi, hreset⟩ :=
      exists_reset_of_h_lt hr (j := j) (k := 1) (by simpa using hlt)
    interval_cases i
    simpa using hreset

/-- Maximal growth is equivalent to an all-ones run. -/
theorem h_eq_iff_run_one {g h : ℕ → ℕ}
    (hr : PeelRecurrence g h) (j k : ℕ) :
    h (j + k) = h j + k ↔
      ∀ i, i < k → g (j + i + 1) = 1 :=
  ⟨run_one_of_h_eq hr k j, h_eq_of_run_one hr j k⟩

end CollatzConjecture.HPeelRunConverse
