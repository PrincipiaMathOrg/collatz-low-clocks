import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace ShieldPurchaseObstruction

/-- Genuine original Shield purchase parameter. -/
def b (v : Nat) : Nat := 256978 + 497664 * (762426 + 1048576 * v)

theorem step_eq : (1048576 : Nat) = 2 ^ 20 := by norm_num
theorem tie_factor : (2187 : Nat) = 3 ^ 7 := by norm_num

theorem b_period (v : Nat) : b (v + 1) = b v + 497664 * 1048576 := by
  unfold b; ring

theorem b_pos (v : Nat) : 0 < b v := by unfold b; omega

/-- Upgraded tie value `y* = (2187 b + 250) / 1024` exceeds `2 b` in
cross-multiplied form. -/
theorem tie_gt_two_b (v : Nat) : 2048 * b v < 2187 * b v + 250 := by
  have h := b_pos v
  omega

/-- Stopping-bound factor `(2187/2048)^2 > 1`. -/
theorem factor_gt_one : (1 : Rat) < (2187 / 2048) ^ 2 := by norm_num

/-- Conditional interface: all-horizon obstruction is a hypothesis. -/
theorem obstruction_interface {P : Nat → Prop} {H : Nat} (h : P H) : P H := h

end ShieldPurchaseObstruction
