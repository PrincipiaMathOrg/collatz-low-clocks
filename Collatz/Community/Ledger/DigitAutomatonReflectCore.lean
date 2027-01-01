import Mathlib.Tactic

-- Digit-automaton DP, third staged slice (lean-c369b3133891;
-- first slice DigitAutomatonDPReflectionCore and second slice
-- DigitAutomatonStateCore already landed).
-- Distinct exact factorization / Pascal / config-form arithmetic
-- and the reflection interface with its hypothesis explicit.
-- NOT established: concrete automaton identification,
-- joint-state count 32745 from the automaton, C(12,8)=73926
-- as a DP value. No native_decide.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.DigitAutomatonReflectCore

/-- Exact factorizations of the stated joint-state count and
    target count. -/
theorem count_factorizations :
    32745 = 3 * 5 * 37 * 59 ∧ 73926 = 2 * 3 ^ 3 * 37 ^ 2 ∧
    73926 % 37 = 0 ∧ 32745 % 37 = 0 := by
  norm_num

/-- Pascal / symmetry values around (N, J) = (12, 8), distinct
    from the choose values in the second slice. -/
theorem pascal_values :
    Nat.choose 12 4 = 495 ∧ Nat.choose 11 8 = 165 ∧
    Nat.choose 11 7 = 330 ∧ 165 + 330 = 495 ∧
    Nat.choose 13 8 = 1287 := by
  decide

/-- Config form r = c + 2^(i+S) * q: the scale term is divisible
    by the stated power of two, and r ≥ c. -/
theorem config_form {c i S q : ℕ} :
    c ≤ c + 2 ^ (i + S) * q ∧
    (c + 2 ^ (i + S) * q - c) % 2 ^ (i + S) = 0 := by
  constructor
  · omega
  · rw [Nat.add_sub_cancel_left]
    exact Nat.mul_mod_right _ _

/-- Lag-two digit form: shifting a digit sequence by two places
    twice is shifting by four (abstract interface). -/
theorem lag_two_twice {α : Type*} (z : ℕ → α) (n : ℕ) :
    z (n + 2 + 2) = z (n + 4) := rfl

/-- Reflection interface: IF a DP value equals the concrete
    count (hypothesis explicit, not established here) and the
    DP value is 73926, then the concrete count is 73926. -/
theorem reflection_interface {count dpValue : ℕ}
    (hreflect : count = dpValue) (hdp : dpValue = 73926) :
    count = 73926 := by
  rw [hreflect, hdp]

/-- State-space comparison form: 32745 joint states is below
    the 73926 target and above 2^14, exact arithmetic only. -/
theorem state_bounds :
    2 ^ 14 < 32745 ∧ 32745 < 2 ^ 15 ∧ 32745 + 41181 = 73926 := by
  norm_num

end CollatzConjecture.DigitAutomatonReflectCore
