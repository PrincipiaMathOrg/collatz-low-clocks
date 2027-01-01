import Mathlib

namespace OneFamilySparseSet

/-- The shortcut Collatz map used throughout the one-family route. -/
def shortcut (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Closed form: y d j = 3^j * 2^d - 1. -/
def y (d j : Nat) : Nat := 3 ^ j * 2 ^ d - 1

/-- One step: applying `shortcut` to y (1+d') j (which is odd) gives y d' (j+1). -/
theorem y_step (d' j : Nat) : shortcut (y (1 + d') j) = y d' (j + 1) := by
  have hX : 0 < 3 ^ j * 2 ^ d' := by positivity
  have hmul : (3:Nat) ^ j * 2 ^ (1 + d') = 2 * (3 ^ j * 2 ^ d') := by
    rw [pow_add, pow_one]; ring
  have hpow2 : (3:Nat) ^ (j + 1) * 2 ^ d' = 3 * (3 ^ j * 2 ^ d') := by rw [pow_succ]; ring
  have hodd : y (1 + d') j % 2 = 1 := by
    unfold y
    rw [hmul]
    omega
  unfold shortcut
  rw [if_neg (by
    unfold y at hodd ⊢
    omega)]
  unfold y
  rw [hmul, hpow2]
  omega

/-- Chaining y_step k times from remaining exponent e down to e-k. -/
theorem y_iterate (e j k : Nat) (hk : k ≤ e) :
    shortcut^[k] (y e j) = y (e - k) (j + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ e := by omega
    have step := ih hk'
    rw [Function.iterate_succ_apply', step]
    have heq : e - k = 1 + (e - k - 1) := by omega
    rw [heq, y_step (e - k - 1) (j + k)]
    have ha : e - k - 1 = e - (k + 1) := by omega
    have hb : j + k + 1 = j + (k + 1) := by omega
    rw [ha, hb]

/-- Main theorem: for every m >= 1, n = 2^m - 1 is in the long-ascent set E
    from Theorem 2 of the one-family certificate (Collatz_One_Family_Reduction.pdf):
    its shortcut orbit never falls below n for the first m steps. In fact it
    strictly increases throughout, since every one of those steps is the
    odd/ascending branch. -/
theorem two_pow_sub_one_ascends (m : Nat) (hm : 1 ≤ m) (k : Nat) (hk : k < m) :
    (2 ^ m - 1) ≤ shortcut^[k] (2 ^ m - 1) := by
  have hbase : (2:Nat) ^ m - 1 = y m 0 := by unfold y; simp
  rw [hbase, y_iterate m 0 k (by omega)]
  unfold y
  have h2 : (2:Nat) ^ m = 2 ^ k * 2 ^ (m - k) := by
    rw [← pow_add]; congr 1; omega
  have hmono : (2:Nat) ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have hfinal : (2:Nat) ^ k * 2 ^ (m - k) ≤ 3 ^ k * 2 ^ (m - k) := by
    first
    | exact Nat.mul_le_mul hmono (le_refl _)
    | gcongr
  simp only [pow_zero, one_mul, Nat.zero_add]
  omega

end OneFamilySparseSet
