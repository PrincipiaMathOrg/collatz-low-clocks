import Mathlib
/-! # Aggregate guard shadow: generic core
Pool-exhaustion claim of critic-parked lean-df6791ab1ddb.
Critic steer: density/model identity, no chain to Q(B) at a buyer.
Only generic finite-verification and shadow-bound interfaces.
No Small(c)/Paid identification, neither open step established. -/
namespace CollatzConjecture.GuardShadowCore

/-- Finite verification interface: checked range covers o ≤ 56. -/
theorem finite_interface {P : ℕ → Prop}
    (h : ∀ i ∈ Finset.range 57, P i) {o : ℕ} (ho : o ≤ 56) : P o :=
  h o (Finset.mem_range.mpr (by omega))

/-- Shadow bound is monotone in the stripped denominator. -/
theorem shadow_mono {a b c : ℝ} (hc : 0 ≤ c) (h : a ≤ b) :
    a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc

/-- Aggregate shadow bound does not give a pointwise guard. -/
theorem aggregate_not_pointwise :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.GuardShadowCore
