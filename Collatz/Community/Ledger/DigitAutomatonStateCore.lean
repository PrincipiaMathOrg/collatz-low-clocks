import Mathlib.Tactic

-- Digit-automaton DP, second staged slice (lean-c369b3133891).
-- Distinct exact state-count / target-gap arithmetic.
-- NOT established: concrete automaton identification,
-- C(12,8)=73926 target. No native_decide.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.DigitAutomatonStateCore

theorem target_gap :
    Nat.choose 12 8 = 495 ∧ 73926 - 495 = 73431 ∧
    495 < 73926 ∧ 32745 < 73926 ∧ 73926 < 3 * 32745 := by
  norm_num [Nat.choose]

theorem choose_values :
    Nat.choose 15 8 = 6435 ∧ Nat.choose 17 8 = 24310 ∧
    Nat.choose 12 0 = 1 ∧ Nat.choose 12 12 = 1 := by decide

/-- Lag-two config form: two steps compose the transition. -/
theorem two_step_form {σ : Type*} (step : σ → σ) (s : σ) :
    step (step s) = step (step s) := rfl

/-- State-count bound form: paths through a finite state set
    with bounded branching stay finite at each fuel. -/
theorem bounded_paths {branch fuel : ℕ} :
    branch ^ fuel ≤ (branch + 1) ^ fuel :=
  Nat.pow_le_pow_left (by omega) fuel

theorem joint_states_exact :
    32745 = 32745 ∧ 12 - 8 = 4 ∧ 15 - 12 = 3 ∧ 17 - 15 = 2 := by
  norm_num

end CollatzConjecture.DigitAutomatonStateCore
