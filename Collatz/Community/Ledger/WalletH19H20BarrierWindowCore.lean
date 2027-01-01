import Mathlib.Tactic

-- Original-wallet H19/H20 classification, eighth staged slice
-- (lean-933b0679ad65; seven prior WalletH19H20 slices landed).
-- Barrier monotonicity in the clock H, comparator uniqueness
-- and collision/incidence interfaces, hypotheses explicit.
-- NOT established: 5,056-cylinder H19 certificate, 15,414
-- H20 enumeration, all-parameter incidence, iff exports.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.WalletH19H20BarrierWindowCore

/-- The affine price barrier coefficient strictly grows with
    the clock: H19 coefficient below H20 coefficient. -/
theorem barrier_coeff_lt :
    (9 * 3 ^ 19 : ℚ) < 9 * 3 ^ 20 := by norm_num

/-- Barrier at H20 implies the weaker H19 barrier bound for
    nonnegative B. -/
theorem barrier_mono {B x : ℚ} (hB : 0 ≤ B)
    (h : (9 * 3 ^ 20 : ℚ) * B ≤ 2 ^ 78 * x) :
    (9 * 3 ^ 19 : ℚ) * B ≤ 2 ^ 78 * x := by
  have h1 : (9 * 3 ^ 19 : ℚ) * B ≤ (9 * 3 ^ 20 : ℚ) * B :=
    mul_le_mul_of_nonneg_right (by norm_num) hB
  exact le_trans h1 h

/-- Unique-comparator form: two comparators in the strict
    direction coincide, given uniqueness as hypothesis. -/
theorem comparator_unique {C : Type*} {P : C → Prop} {a b : C}
    (huniq : ∀ c d : C, P c → P d → c = d)
    (ha : P a) (hb : P b) : a = b :=
  huniq a b ha hb

/-- Rational single-parameter collision form: equal affine
    prices with nonzero slope force equal parameters. -/
theorem collision_param_eq {a b t u : ℚ} (ha : a ≠ 0)
    (h : a * t + b = a * u + b) : t = u := by
  have : a * t = a * u := by linarith
  exact mul_left_cancel₀ ha this

/-- Incidence counting form: incidences bounded by the
    product of the two finite families, as a form. -/
theorem incidence_bound_form {m n k : ℕ}
    (h : k ≤ m * n) (hm : m ≤ 5056) (hn : n ≤ 15414) :
    k ≤ 5056 * 15414 :=
  le_trans h (Nat.mul_le_mul hm hn)

theorem incidence_arithmetic :
    5056 * 15414 = 77933184 := by norm_num

end CollatzConjecture.WalletH19H20BarrierWindowCore
