import Mathlib
import Collatz.Community.Ledger.OddRunExact
import Collatz.Community.Ledger.HercherRunStep

/-!
# (L20) on actual orbits

For a run start `a = 2^k h - 1` with `h` odd (a run of exactly `k` odd steps of
`T = shortcutStep`), the value `a' = T^{k+1} a` after the first halving satisfies
`2 a' < (a + 1)^(log₂ 3)`, and so does every later value reached by halvings.
This combines `OddRunExact.next_start_bound`, `OddRunExact.start_ge` and
`HercherRunStep.run_step`; it is the per-run hypothesis of `RunChainBound.run_chain`.
-/

namespace CollatzConjecture.RunStepOrbit

open Function

theorem orbit_step (k h : ℕ) (hh : h % 2 = 1) :
    (2 * (shortcutStep^[k + 1] (2 ^ k * h - 1) : ℕ) : ℝ) <
      (((2 ^ k * h - 1 : ℕ) : ℝ) + 1) ^ Real.logb 2 3 := by
  have hk := OddRunExact.start_ge k h (by omega)
  have hb := OddRunExact.next_start_bound k h hh
  have h' : 2 ^ (k + 1) * shortcutStep^[k + 1] (2 ^ k * h - 1) <
      3 ^ k * (2 ^ k * h - 1 + 1) := by
    rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc, mul_left_comm] at *
    linarith
  have := HercherRunStep.run_step hk h'
  exact_mod_cast this

/-- Any later value `b ≤ T^{k+1} a` (e.g. after further halvings) obeys the same bound. -/
theorem orbit_step_le (k h b : ℕ) (hh : h % 2 = 1)
    (hb : b ≤ shortcutStep^[k + 1] (2 ^ k * h - 1)) :
    (2 * (b : ℝ)) < (((2 ^ k * h - 1 : ℕ) : ℝ) + 1) ^ Real.logb 2 3 := by
  have := orbit_step k h hh
  have hb' : (b : ℝ) ≤ (shortcutStep^[k + 1] (2 ^ k * h - 1) : ℕ) := by exact_mod_cast hb
  push_cast at this
  linarith

end CollatzConjecture.RunStepOrbit
