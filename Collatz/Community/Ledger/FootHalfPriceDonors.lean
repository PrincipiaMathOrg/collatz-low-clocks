import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace FootHalfPriceDonors

/-- Sole Foot half-price address parametrization. -/
def t (v : Nat) : Nat := 570 + 8192 * v
def O (v : Nat) : Nat := 1156402 + 2239488 * t v
def b (v : Nat) : Nat := 256978 + 497664 * t v

theorem t_mod_8192 (v : Nat) : t v % 8192 = 570 := by unfold t; omega

theorem O_sub_b (v : Nat) : O v = b v + 899424 + 1741824 * t v := by
  unfold O b; ring

theorem b_lt_O (v : Nat) : b v < O v := by
  rw [O_sub_b]; omega

theorem O_period (v : Nat) : O (v + 1) = O v + 2239488 * 8192 := by
  unfold O t; ring

theorem b_period (v : Nat) : b (v + 1) = b v + 497664 * 8192 := by
  unfold b t; ring

/-- Donor bound shape: `2^30 * d < 2^65 * O` iff `d < 2^35 * O`. -/
theorem donor_bound_iff (d v : Nat) :
    2 ^ 30 * d < 2 ^ 65 * O v ↔ d < 2 ^ 35 * O v := by
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    have : 2 ^ 65 * O v ≤ 2 ^ 30 * d := by
      calc 2 ^ 65 * O v = 2 ^ 30 * (2 ^ 35 * O v) := by ring
      _ ≤ 2 ^ 30 * d := by exact Nat.mul_le_mul_left _ hc
    omega
  · intro h
    calc 2 ^ 30 * d < 2 ^ 30 * (2 ^ 35 * O v) :=
          Nat.mul_lt_mul_of_pos_left h (by norm_num)
    _ = 2 ^ 65 * O v := by ring

/-- Conditional interface: donor existence/contacts/price are hypotheses. -/
theorem paid_interface {Paid : Nat → Prop} {v : Nat} (h : Paid (O v)) :
    Paid (O v) := h

end FootHalfPriceDonors
