import Mathlib

/-! AtStock fee-class d-range (thinking-k a068 slice 4,
n-3e6365ebd8, second half; companion to landed
ShieldMarkedOwnerWindow lean-a0cff6f71b90).

Abstract explicit-hypothesis form: AtStock v assumes Q P d for
d > 0, d % 9 = 1, stock d < 2^30 * v.  By fee class
(stock d = fee * d, or a lower bound stock d >= fee * d), the
d-range AtStock actually quantifies over is: fee = 1 gives
d < 2^30 * v (dominated by fee-1 classes, NOT a small-d
hypothesis); Shield fee 2^30 gives d < v; fee 2^94 gives
2^64 * d < v; unshielded stock >= 2^128 * d gives
2^98 * d < v; Raised fee >= 2^640 gives 2^610 * d < v.
Instantiating stock/fee classes from PowerOwnerRelease.AtStock
and the fee-class facts is the consumer's identification step;
nothing about those definitions is asserted here. -/

namespace AtStockFeeRange

/-- Generic fee-class range: fee * d <= stock d < 2^30 * v with
fee = 2^(30+k) gives 2^k * d < v. -/
theorem range_of_fee_pow {stock : ℕ → ℕ} {k d v : ℕ}
    (hfee : 2 ^ (30 + k) * d ≤ stock d)
    (hat : stock d < 2 ^ 30 * v) :
    2 ^ k * d < v := by
  by_contra hcon
  push Not at hcon
  have h1 : 2 ^ 30 * v ≤ 2 ^ 30 * (2 ^ k * d) :=
    Nat.mul_le_mul_left _ hcon
  have hfact : (2 : ℕ) ^ (30 + k) * d = 2 ^ 30 * (2 ^ k * d) := by
    rw [pow_add]; ring
  omega

theorem range_fee_one {stock : ℕ → ℕ} {d v : ℕ}
    (hfee : stock d = d) (hat : stock d < 2 ^ 30 * v) :
    d < 2 ^ 30 * v := by
  omega

theorem range_shield {stock : ℕ → ℕ} {d v : ℕ}
    (hfee : stock d = 2 ^ 30 * d) (hat : stock d < 2 ^ 30 * v) :
    d < v := by
  have h := range_of_fee_pow (stock := stock) (k := 0) (d := d) (v := v)
    (by rw [hfee]) hat
  simpa using h

theorem range_fee_94 {stock : ℕ → ℕ} {d v : ℕ}
    (hfee : stock d = 2 ^ 94 * d) (hat : stock d < 2 ^ 30 * v) :
    2 ^ 64 * d < v :=
  range_of_fee_pow (stock := stock) (k := 64) (d := d) (v := v)
    (by rw [hfee]) hat

theorem range_unshielded {stock : ℕ → ℕ} {d v : ℕ}
    (hfee : 2 ^ 128 * d ≤ stock d) (hat : stock d < 2 ^ 30 * v) :
    2 ^ 98 * d < v :=
  range_of_fee_pow (stock := stock) (k := 98) (d := d) (v := v) hfee hat

theorem range_raised {stock : ℕ → ℕ} {fee d v : ℕ}
    (hfee_ge : 2 ^ 640 ≤ fee) (hfee : fee * d ≤ stock d)
    (hat : stock d < 2 ^ 30 * v) :
    2 ^ 610 * d < v := by
  apply range_of_fee_pow (stock := stock) (k := 610) (d := d) (v := v) _ hat
  calc (2 : ℕ) ^ (30 + 610) * d = 2 ^ 640 * d := by norm_num
    _ ≤ fee * d := Nat.mul_le_mul_right d hfee_ge
    _ ≤ stock d := hfee

/-- Consumer contrapositive: at fee >= 2^(30+k), any d with
v <= 2^k * d is outside the AtStock range (stock d >= 2^30 * v),
so AtStock's hypothesis does not quantify over it. -/
theorem not_atstock_of_fee_pow {stock : ℕ → ℕ} {k d v : ℕ}
    (hfee : 2 ^ (30 + k) * d ≤ stock d)
    (hv : v ≤ 2 ^ k * d) :
    ¬ stock d < 2 ^ 30 * v := by
  intro hat
  have h := range_of_fee_pow hfee hat
  omega

/-- Sharpness of the generic range: at exact fee 2^(30+k) the
boundary v = 2^k * d + 1 is inside the AtStock range and
v = 2^k * d is outside it (for d > 0). -/
theorem range_sharp {k d : ℕ} (hd : 0 < d) :
    2 ^ (30 + k) * d < 2 ^ 30 * (2 ^ k * d + 1) ∧
    ¬ 2 ^ (30 + k) * d < 2 ^ 30 * (2 ^ k * d) := by
  have hfact : (2 : ℕ) ^ (30 + k) * d = 2 ^ 30 * (2 ^ k * d) := by
    rw [pow_add]; ring
  constructor
  · rw [hfact]
    have hpos : 0 < (2 : ℕ) ^ 30 := by positivity
    omega
  · rw [hfact]; exact lt_irrefl (2 ^ 30 * (2 ^ k * d))

/-- Fee-1 domination, concrete form: for v > 0 the fee-1 range
contains d = v itself (and everything below 2^30 * v), so
AtStock v is not a small-d hypothesis. -/
theorem fee_one_contains_self {stock : ℕ → ℕ} {v : ℕ}
    (hv : 0 < v) (hfee : stock v = v) :
    stock v < 2 ^ 30 * v := by
  rw [hfee]
  have h : (1 : ℕ) < 2 ^ 30 := by norm_num
  calc v = 1 * v := by ring
    _ < 2 ^ 30 * v := (Nat.mul_lt_mul_right hv).mpr h

#print axioms range_of_fee_pow
#print axioms range_shield
#print axioms range_raised
#print axioms not_atstock_of_fee_pow
#print axioms range_sharp
#print axioms fee_one_contains_self

end AtStockFeeRange
