import Collatz.Community.Ledger.Row314FullPendingRow
import Mathlib.Tactic.IntervalCases

namespace CollatzConjecture.Row314FullPendingRowClient
open Row314FiniteDyadicPrefix Row314FullPendingRow

/-- On the actual infinite row at 19 the timeout at 3 already costs the threshold. -/
theorem row_nineteen_clock_four : (1:ℝ)/256 ≤ W 19 4 := by
  by_contra! h
  obtain ⟨k,hk,hit⟩ := hit_of_pass (n := 3) (by decide) (by decide) h
  interval_cases k <;> revert hit <;> decide

theorem one_bad_column {i n : ℕ} (hn : 0 < n) (bound : n ≤ i) (bad : ¬ ReachesOne n) :
    ∃ e : ℕ, 2^e*n ≤ i ∧ i < 2*(2^e*n) ∧ ¬ ReachesOne (2^e*n) ∧
      ∀ H, (1:ℝ)/256 ≤ pending i H (2^e*n) := failed_octave hn bound bad

/-- The measured strict passes must occur at unbounded spatial indices. -/
theorem genuine_reachability :
    (∀ N : ℕ, ∃ i ≥ N, ∃ H, W i H < 1/256) ↔ ∀ n, 0 < n → ReachesOne n :=
  cofinal_pass_iff

end CollatzConjecture.Row314FullPendingRowClient
