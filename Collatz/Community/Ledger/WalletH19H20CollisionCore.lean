import Mathlib.Tactic

-- Original-wallet H19/H20 classification, sixth staged slice
-- (lean-933b0679ad65; prior WalletH19H20 slices landed).
-- Distinct rational-collision and reciprocal-pair interfaces
-- with hypotheses explicit, plus exact count arithmetic.
-- NOT established: 5,056-cylinder H19 certificate, 15,414
-- H20 enumeration, all-parameter incidence, iff exports.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.WalletH19H20CollisionCore

/-- Exact count gcd/parity arithmetic (counts only). -/
theorem count_gcd_arithmetic :
    Nat.gcd 5056 15414 = 2 ∧ 5056 = 2 * 2528 ∧
    15414 = 2 * 7707 ∧ 5056 % 9 = 7 ∧ 15414 % 9 = 6 := by
  norm_num

/-- Rational single-parameter collision: equal affine prices
    with distinct slopes determine the parameter uniquely,
    as a form. -/
theorem collision_unique_form {s t a b c : ℚ}
    (hst : s ≠ t)
    (h1 : s * a + c = t * a + c)
    (h2 : s * b + c = t * b + c) :
    a = b := by
  have ha : (s - t) * a = 0 := by linarith
  have hb : (s - t) * b = 0 := by linarith
  have hne : s - t ≠ 0 := sub_ne_zero.mpr hst
  have : a = 0 := by
    rcases mul_eq_zero.mp ha with h | h
    · exact absurd h hne
    · exact h
  have : b = 0 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact absurd h hne
    · exact h
  rw [‹a = 0›, ‹b = 0›]

/-- Reciprocal pair: if r * s = 1 and r * t = 1 with r ≠ 0
    then s = t, as a form. -/
theorem reciprocal_unique_form {r s t : ℚ}
    (hr : r ≠ 0) (h1 : r * s = 1) (h2 : r * t = 1) :
    s = t := by
  have : r * s = r * t := by rw [h1, h2]
  exact mul_left_cancel₀ hr this

/-- Barrier monotonicity in H, as a form: the H=20 barrier
    coefficient strictly exceeds the H=19 coefficient, so a
    price bound at H=20 with positive B implies the H=19
    bound. -/
theorem barrier_mono_form {B x : ℚ}
    (hB : 0 < B)
    (h : (9 * 3 ^ 20 : ℚ) * B ≤ 2 ^ 78 * x) :
    (9 * 3 ^ 19 : ℚ) * B ≤ 2 ^ 78 * x := by
  have hle : (9 * 3 ^ 19 : ℚ) * B ≤ (9 * 3 ^ 20 : ℚ) * B := by
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hB)
    norm_num
  exact le_trans hle h

/-- Strict-direction comparator: at most one strict direction
    holds between two prices, as a form. -/
theorem comparator_direction_form {p q : ℚ} :
    ¬ (p < q ∧ q < p) := by
  rintro ⟨h1, h2⟩
  exact lt_irrefl p (lt_trans h1 h2)

end CollatzConjecture.WalletH19H20CollisionCore
