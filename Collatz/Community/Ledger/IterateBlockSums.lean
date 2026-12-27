import Mathlib
import Collatz.Community.Ledger.InverseTreeAverage

/-! # `T^k` preserves arithmetic means over blocks of length `2^k`

On a class `r + 2^k q` the map `T^k` (`T = shortcutStep`) is affine with slope `3^e / 2^k`,
`e` the number of odd steps of `r`. The slopes `3^e` sum to `4^k = (2^k)^2` over the `2^k`
classes (`sum_three_pow_odd`), so `T^k` moves no mass on average:

* `sum_iterate_block`: the sum of `T^k` over the block `[2^k M, 2^k (M+1))` is the sum over the
  first block plus `4^k M`, exactly as for the identity map;
* `sum_displacement_block`: the total displacement `∑ (T^k n - n)` is the same over every block;
* `sum_displacement_range`: over the first `M` blocks it is `M` times that of the first block;
* `two_mul_sum_iterate`: `2 ∑_{n < 2^k M} T^k n + 4^k M = 2 M ∑_{r < 2^k} T^k r + 4^k M^2`.

So the sums of `T^k n` and of `n` over `n < 2^k M` differ by a term linear in `M`. -/

namespace CollatzConjecture.IterateBlockSums

open CollatzConjecture Finset TerrasBadCount

/-- The slopes `3^e` of the `2^k` classes sum to `4^k`. -/
theorem sum_three_pow_odd (k : ℕ) : ∑ r ∈ range (2 ^ k), 3 ^ odd k r = 4 ^ k := by
  have h := KorecDensity.pair_weight_sum 3 1 k
  simp only [one_pow, mul_one] at h
  calc ∑ r ∈ range (2 ^ k), 3 ^ odd k r = (3 + 1) ^ k := h
    _ = 4 ^ k := by norm_num

/-- The sum of `T^k` over the block `[2^k M, 2^k (M+1))`. -/
theorem sum_iterate_block (k M : ℕ) :
    ∑ r ∈ range (2 ^ k), shortcutStep^[k] (r + 2 ^ k * M) =
      ∑ r ∈ range (2 ^ k), shortcutStep^[k] r + 4 ^ k * M := by
  rw [← sum_three_pow_odd k, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => InverseTreeAverage.iterate_add k r M

/-- `2 ∑_{n < 2^k M} T^k n + 4^k M = 2 M ∑_{r < 2^k} T^k r + 4^k M^2`. -/
theorem two_mul_sum_iterate (k M : ℕ) :
    2 * ∑ n ∈ range (2 ^ k * M), shortcutStep^[k] n + 4 ^ k * M =
      2 * M * ∑ r ∈ range (2 ^ k), shortcutStep^[k] r + 4 ^ k * M ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hb : ∑ x ∈ range (2 ^ k), shortcutStep^[k] (2 ^ k * M + x) =
        ∑ r ∈ range (2 ^ k), shortcutStep^[k] r + 4 ^ k * M := by
      rw [← sum_iterate_block k M]
      exact sum_congr rfl fun x _ => by rw [Nat.add_comm (2 ^ k * M) x]
    rw [mul_add_one (2 ^ k) M, sum_range_add, hb]
    linarith [ih]

/-- The total displacement of `T^k` is the same over every block of length `2^k`. -/
theorem sum_displacement_block (k M : ℕ) :
    ∑ r ∈ range (2 ^ k),
        (((shortcutStep^[k] (r + 2 ^ k * M) : ℕ) : ℤ) - ((r + 2 ^ k * M : ℕ) : ℤ)) =
      ∑ r ∈ range (2 ^ k), (((shortcutStep^[k] r : ℕ) : ℤ) - ((r : ℕ) : ℤ)) := by
  have hterm : ∀ r ∈ range (2 ^ k),
      (((shortcutStep^[k] (r + 2 ^ k * M) : ℕ) : ℤ) - ((r + 2 ^ k * M : ℕ) : ℤ)) =
        (((shortcutStep^[k] r : ℕ) : ℤ) - ((r : ℕ) : ℤ)) +
          ((3 : ℤ) ^ odd k r - 2 ^ k) * (M : ℤ) := fun r _ => by
    rw [InverseTreeAverage.iterate_add]
    push_cast
    ring
  have hz : (∑ r ∈ range (2 ^ k), (3 : ℤ) ^ odd k r) = 4 ^ k := by
    exact_mod_cast sum_three_pow_odd k
  have h4 : (4 : ℤ) ^ k = 2 ^ k * 2 ^ k := by
    rw [← mul_pow]
    norm_num
  have hzero : ∑ r ∈ range (2 ^ k), ((3 : ℤ) ^ odd k r - 2 ^ k) = 0 := by
    rw [sum_sub_distrib, sum_const, card_range, hz, nsmul_eq_mul, h4, Nat.cast_pow,
      Nat.cast_ofNat, sub_self]
  refine (sum_congr rfl hterm).trans ?_
  rw [sum_add_distrib, ← sum_mul, hzero, zero_mul, add_zero]

/-- Over the first `M` blocks the total displacement of `T^k` is `M` times that of the first
block: the mean displacement does not depend on `M`. -/
theorem sum_displacement_range (k M : ℕ) :
    ∑ n ∈ range (2 ^ k * M), (((shortcutStep^[k] n : ℕ) : ℤ) - ((n : ℕ) : ℤ)) =
      (M : ℤ) * ∑ r ∈ range (2 ^ k), (((shortcutStep^[k] r : ℕ) : ℤ) - ((r : ℕ) : ℤ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hb : ∑ x ∈ range (2 ^ k),
        (((shortcutStep^[k] (2 ^ k * M + x) : ℕ) : ℤ) - ((2 ^ k * M + x : ℕ) : ℤ)) =
        ∑ r ∈ range (2 ^ k), (((shortcutStep^[k] r : ℕ) : ℤ) - ((r : ℕ) : ℤ)) := by
      rw [← sum_displacement_block k M]
      exact sum_congr rfl fun x _ => by rw [Nat.add_comm (2 ^ k * M) x]
    rw [mul_add_one (2 ^ k) M, sum_range_add, ih, hb]
    push_cast
    ring

end CollatzConjecture.IterateBlockSums
