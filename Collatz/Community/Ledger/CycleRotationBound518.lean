import Mathlib

/-!
# Cycle linear-form 5/18 run-of-1s log bound (sharpening the 1/3 constant)

Self-contained `import Mathlib` real-analysis proof of the sharp `5/18` upper bound on the
linear-form defect `S ln 2 - K ln 3` along consecutive odd shortcut steps (`n ↦ (3n+1)/2`):

1. Elementary single-step bound: `0 < log (1 + 1 / (3n)) < 1 / (3n)`.
2. Two-step pair bound: for any `n ≥ 1`, `n' = (3n+1)/2` gives
   `log (1 + 1/(3n)) + log (1 + 1/(3n')) < 5 / (9n) = 2 * (5 / (18n))`.
3. General `r`-step geometric average bound: for every `r ≥ 2`,
   `(1 / (3r)) * ∑_{j=0}^{r-1} (2/3)^j ≤ 5 / 18` (with exact equality at `r = 2`).
4. Lower-bound multiplier arithmetic: replacing `1/3` by `5/18` multiplies every minimum-bound
   threshold `X` by `6/5` (`(1/3) / (5/18) = 6/5`).

No `sorry`, no axioms beyond standard, no `native_decide`.
-/

namespace CycleRotationBound518

open Real Finset

/-- Elementary upper bound `log (1 + x) < x` for `x > 0`. -/
theorem log_one_add_lt {x : ℝ} (hx : 0 < x) : Real.log (1 + x) < x := by
  have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + x) (by linarith : 1 + x ≠ 1)
  linarith

/-- Single odd-step defect bound: `0 < log (1 + 1/(3n)) < 1/(3n)`. -/
theorem single_step_log_bound {n : ℝ} (hn : 0 < n) :
    0 < Real.log (1 + 1 / (3 * n)) ∧ Real.log (1 + 1 / (3 * n)) < 1 / (3 * n) := by
  have hx : 0 < 1 / (3 * n) := by positivity
  exact ⟨Real.log_pos (by linarith), log_one_add_lt hx⟩

/-- Consecutive odd-step pair bound: if `n ≥ 1` and `n' ≥ 3*n/2`, then
`log (1 + 1/(3n)) + log (1 + 1/(3n')) < 5/(9n) = 2 * (5/(18n))`. -/
theorem pair_odd_step_bound {n n' : ℝ} (hn : 0 < n) (hn' : 3 * n / 2 ≤ n') :
    Real.log (1 + 1 / (3 * n)) + Real.log (1 + 1 / (3 * n')) < 5 / (9 * n) := by
  have hn'_pos : 0 < n' := by linarith
  have h1 : Real.log (1 + 1 / (3 * n)) < 1 / (3 * n) := (single_step_log_bound hn).2
  have h2 : Real.log (1 + 1 / (3 * n')) < 1 / (3 * n') := (single_step_log_bound hn'_pos).2
  have h3 : 1 / (3 * n') ≤ 2 / (9 * n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hsum : 1 / (3 * n) + 2 / (9 * n) = 5 / (9 * n) := by
    field_simp
    ring
  linarith

/-- Closed form for the geometric sum `∑_{j=0}^{r-1} (2/3)^j = 3 * (1 - (2/3)^r)`. -/
theorem geom_sum_two_thirds (r : ℕ) :
    (∑ j ∈ range r, ((2 : ℚ) / 3) ^ j) = 3 * (1 - ((2 : ℚ) / 3) ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

/-- Average defect coefficient per odd step in a run of length `r ≥ 2` is at most `5/18`.
Exact equality holds at `r = 2`. -/
theorem run_avg_le_five_eighteenths (r : ℕ) (hr : 2 ≤ r) :
    (∑ j ∈ range r, ((2 : ℚ) / 3) ^ j) / (3 * r) ≤ 5 / 18 := by
  rw [geom_sum_two_thirds]
  have hpos : (0 : ℚ) < 3 * r := by positivity
  rw [div_le_iff₀ hpos]
  -- Need 3 * (1 - (2/3)^r) ≤ (5/18) * (3*r) = (5/6)*r, i.e. 18 - 18*(2/3)^r ≤ 5*r.
  rcases eq_or_lt_of_le hr with rfl | hgt
  · norm_num
  · rcases eq_or_lt_of_le (show 3 ≤ r from hgt) with rfl | hgt3
    · norm_num
    · have hpow : (0 : ℚ) ≤ ((2 : ℚ) / 3) ^ r := by positivity
      have hr4 : (4 : ℚ) ≤ r := by exact_mod_cast (show 4 ≤ r from hgt3)
      linarith

/-- Equality holds strictly at `r = 2`. -/
theorem run_avg_eq_at_two :
    (∑ j ∈ range 2, ((2 : ℚ) / 3) ^ j) / (3 * 2) = 5 / 18 := by
  norm_num [Finset.sum_range_succ]

/-- Multiplier gain from replacing `1/3` by `5/18`. -/
theorem multiplier_six_fifths : ((1 : ℚ) / 3) / (5 / 18) = 6 / 5 := by norm_num

end CycleRotationBound518
