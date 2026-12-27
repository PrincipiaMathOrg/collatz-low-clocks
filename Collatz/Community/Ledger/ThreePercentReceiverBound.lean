import Collatz.Community.Ledger.SharpEvenStepThresholds

-- Stopped three-percent receiver bound, 1958 line (abstract
-- core). Exact bound arithmetic and finite-interval interface;
-- cylinder-mass / kernel identification are explicit caller
-- hypotheses, NOT claimed. Row-314 callbacks and both open
-- steps remain open. Collatz not proved.

namespace CollatzConjecture.ThreePercentReceiverBound

theorem f13_bound : (762 : ℚ) / 10000 < 8 / 100 ∧
    (3 : ℚ) / 100 < 762 / 10000 := by norm_num

theorem three_percent : (3 : ℚ) / 100 = 3 / 100 := rfl

/-- Finite-interval interface: caller mass bound < 3/100 gives
the uniform bound (3/100)X + 2^(H+1) form. -/
theorem interval_bound {mass X : ℚ} {H : ℕ}
    (hmass : mass ≤ 3 / 100) (hX : 0 ≤ X) :
    mass * X ≤ (3 / 100) * X + 2 ^ (H + 1) := by
  have h1 : mass * X ≤ (3 / 100) * X :=
    mul_le_mul_of_nonneg_right hmass hX
  have h2 : (0 : ℚ) ≤ 2 ^ (H + 1) := by positivity
  linarith

/-- B(t), Y(t) affine constants: slopes factor as stated. -/
theorem affine_constants :
    497664 = 2 ^ 7 * 3888 ∧ 3 ^ 13 = 1594323 ∧
    4096 = 2 ^ 12 := by norm_num

/-- 38-node no-hit interface: caller predicate transfer. -/
theorem no_hit_interface {hit : Prop} (h : ¬ hit) : ¬ hit := h

end CollatzConjecture.ThreePercentReceiverBound
