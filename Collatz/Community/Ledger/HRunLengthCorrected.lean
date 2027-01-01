import Mathlib

/-!
Corrected h-run length corollary (abstract peel).

Source: Principia note `n-9689c30056` (h recurrence, paper) and
auditor note `n-106d676259`: the stated corollary
"`h_i - 1` equals the length of the consecutive `g = 1` run ending
at `i`" is FALSE in the initial run (`b0 = 7` gives `h0 = 3`,
`g1 = 1`, `h1 = 4`, run length `1`).  This file formalizes the
counterexample values, the sound recurrence consequences, and the
repaired formulas: initial run `h_i = h_0 + i`, and after a
`g >= 2` reset, `k` further ones give `h = 1 + k` with run `k`.
The peel identification of `g, h` with `v2` quantities is a caller
hypothesis; nothing about Collatz orbits is claimed.
-/

namespace CollatzConjecture.HRunLengthCorrected

/-- Length of the consecutive `g = 1` run ending at index `i`
(indices start at 1; `run g 0 = 0`). -/
def run (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if g (i + 1) = 1 then run g i + 1 else 0

theorem run_zero (g : ℕ → ℕ) : run g 0 = 0 := rfl

theorem run_succ_one {g : ℕ → ℕ} {i : ℕ} (hg : g (i + 1) = 1) :
    run g (i + 1) = run g i + 1 := by
  simp [run, hg]

theorem run_succ_ne_one {g : ℕ → ℕ} {i : ℕ} (hg : g (i + 1) ≠ 1) :
    run g (i + 1) = 0 := by
  simp [run, hg]

/-- The stated corollary fails in the initial run: with
`h 0 = 3`, `g 1 = 1`, `h 1 = 4` (the `b0 = 7` values), the run
ending at `1` has length `1` but `h 1 - 1 = 3`. -/
theorem initial_run_counterexample :
    ∃ g h : ℕ → ℕ, h 0 = 3 ∧ g 1 = 1 ∧ h 1 = h 0 + 1 ∧
      run g 1 = 1 ∧ h 1 - 1 ≠ run g 1 := by
  refine ⟨fun _ => 1, fun i => 3 + i, rfl, rfl, rfl, ?_, ?_⟩ <;>
    simp [run]

/-- Sound recurrence hypotheses from the peel: at each step
`i + 1`, either `g = 1` and `h` increments, or `g >= 2` and
`h` resets to `1`. -/
structure PeelRecurrence (g h : ℕ → ℕ) : Prop where
  step : ∀ i, g (i + 1) = 1 ∨ 2 ≤ g (i + 1)
  one : ∀ i, g (i + 1) = 1 → h (i + 1) = h i + 1
  reset : ∀ i, 2 ≤ g (i + 1) → h (i + 1) = 1

/-- Repaired initial-run formula: if every `g` up to `i` is `1`,
then `h i = h 0 + i` and the run length is `i`, so
`h i - 1 = run g i + (h 0 - 1)` when `h 0 >= 1`. -/
theorem initial_run {g h : ℕ → ℕ} (hr : PeelRecurrence g h) :
    ∀ i, (∀ j, 1 ≤ j → j ≤ i → g j = 1) →
      h i = h 0 + i ∧ run g i = i := by
  intro i
  induction i with
  | zero => intro _; exact ⟨by simp, rfl⟩
  | succ i ih =>
    intro hall
    have hi := ih (fun j hj1 hj2 => hall j hj1 (le_trans hj2 (Nat.le_succ i)))
    have hg : g (i + 1) = 1 := hall (i + 1) (Nat.succ_pos i) le_rfl
    constructor
    · rw [hr.one i hg, hi.1]; omega
    · rw [run_succ_one hg, hi.2]

/-- Repaired reset formula: after a reset `g r >= 2` (`r >= 1`),
`k` further ones give `h (r + k) = 1 + k` and run length `k`,
so there `h - 1 = run` exactly, with no freedom. -/
theorem after_reset {g h : ℕ → ℕ} (hr : PeelRecurrence g h)
    {r : ℕ} (hr1 : 1 ≤ r) (hreset : 2 ≤ g r) :
    ∀ k, (∀ j, 1 ≤ j → j ≤ k → g (r + j) = 1) →
      h (r + k) = 1 + k ∧ run g (r + k) = k := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hhr : h (r' + 1) = 1 := hr.reset r' hreset
  have hrunr : run g (r' + 1) = 0 :=
    run_succ_ne_one (by omega)
  intro k
  induction k with
  | zero => intro _; exact ⟨by simpa using hhr, by simpa using hrunr⟩
  | succ k ih =>
    intro hall
    have hk := ih (fun j hj1 hj2 =>
      hall j hj1 (le_trans hj2 (Nat.le_succ k)))
    have hg : g (r' + 1 + (k + 1)) = 1 :=
      hall (k + 1) (Nat.succ_pos k) le_rfl
    have hidx : r' + 1 + (k + 1) = (r' + 1 + k) + 1 := by omega
    rw [hidx] at hg
    constructor
    · rw [hidx, hr.one _ hg, hk.1]; omega
    · rw [hidx, run_succ_one hg, hk.2]

/-- Reset itself: `g (i+1) >= 2` forces `h (i+1) = 1` and
run length `0` at `i + 1`. -/
theorem reset_values {g h : ℕ → ℕ} (hr : PeelRecurrence g h)
    {i : ℕ} (hg : 2 ≤ g (i + 1)) :
    h (i + 1) = 1 ∧ run g (i + 1) = 0 :=
  ⟨hr.reset i hg, run_succ_ne_one (by omega)⟩

/-- One-step increment: `g (i+1) = 1` increments both `h` and
the run length, so `h - run` is invariant across a one-step. -/
theorem one_step_invariant {g h : ℕ → ℕ} (hr : PeelRecurrence g h)
    {i : ℕ} (hg : g (i + 1) = 1) :
    h (i + 1) = h i + 1 ∧ run g (i + 1) = run g i + 1 ∧
      h (i + 1) - run g (i + 1) = h i - run g i := by
  refine ⟨hr.one i hg, run_succ_one hg, ?_⟩
  rw [hr.one i hg, run_succ_one hg]
  omega

/-- Global bound: `h i <= max (h 0) 1 + i` under the recurrence;
in particular no run can make `h` jump by more than one per
index, and resets only decrease it to `1`. -/
theorem h_le {g h : ℕ → ℕ} (hr : PeelRecurrence g h) :
    ∀ i, h i ≤ max (h 0) 1 + i := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rcases hr.step i with hg | hg
    · rw [hr.one i hg]; omega
    · rw [hr.reset i hg]; omega

end CollatzConjecture.HRunLengthCorrected
