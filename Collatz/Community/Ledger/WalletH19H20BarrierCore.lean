import Mathlib.Tactic

-- Original-wallet H19/H20, second staged slice (lean-933b0679ad65).
-- Distinct exact barrier-scaling / count-band arithmetic.
-- NOT established: certificates, enumeration, incidence, iff exports.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.WalletH19H20BarrierCore

theorem count_bands :
    15414 - 5056 = 10358 ∧ 5056 - 10 = 5046 ∧
    3 * 5056 < 15414 ∧ 15414 < 4 * 5056 := by norm_num

theorem barrier_triples :
    9 * 3 ^ 20 = 3 * (9 * 3 ^ 19) ∧
    31381059609 = 3 * 10460353203 := by norm_num

/-- Height-step barrier form: tripling the price coefficient
    preserves a barrier bound only with tripled budget. -/
theorem barrier_step {c B x : ℕ}
    (h : (3 * c) * B ≤ x) : c * B ≤ x := by
  have : c * B ≤ (3 * c) * B := by
    apply Nat.mul_le_mul_right; omega
  exact le_trans this h

/-- Strict-direction comparator form: a strict comparator
    excludes equality of the compared quantities. -/
theorem strict_excludes_eq {a b : ℕ} (h : a < b) : a ≠ b := by omega

/-- Acceptance dichotomy form at the next height. -/
theorem acceptance_cases {accept direct comparator : Prop}
    (h : accept ↔ direct ∨ comparator) (ha : accept) :
    direct ∨ comparator := h.mp ha

theorem barrier_headroom :
    10460353203 < 2 ^ 78 ∧ 31381059609 < 2 ^ 78 := by norm_num

end CollatzConjecture.WalletH19H20BarrierCore
