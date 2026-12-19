import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-! # The total stopping time of `2^k - 1` is at least `5k/2`

Every start `n` that reaches `1` in `j` shortcut steps has `n ≤ 2^j`
(`le_two_pow_of_shortcutIterate_eq_one`), so `j ≥ log₂ n`. The starts `2^k - 1` need more: their
first `k` steps are odd, `T^j (2^k - 1) = 3^j 2^(k-j) - 1` for `j ≤ k` (`iterate_mersenne`), so
the orbit first climbs to `3^k - 1`.

* `two_pow_mul_le_of_reach`: if `2^k - 1`, `k ≥ 2`, reaches `1` at time `j`, then
  `2^k (3^k - 1) ≤ 2^j`.
* `five_mul_le_of_reach`: then `5 k ≤ 2 j`. So infinitely many `n` have total stopping time at
  least `(5/2) log₂ (n + 1)`, if finite. (At `k = 2`: `3 → 5 → 8 → 4 → 2 → 1`, `j = 5`.) -/

namespace CollatzConjecture.MersenneTotalStopping

open CollatzConjecture

/-- `T^j (2^k - 1) = 3^j 2^(k-j) - 1` for `j ≤ k`. -/
theorem iterate_mersenne {j k : ℕ} (hj : j ≤ k) :
    shortcutStep^[j] (2 ^ k - 1) = 3 ^ j * 2 ^ (k - j) - 1 := by
  have h := shortcutIterate_two_pow_mul_sub_one j (2 ^ (k - j))
  rw [← pow_add, Nat.add_sub_cancel' hj] at h
  exact h

/-- For `k ≥ 2` the first `k` iterates of `2^k - 1`, and the start, are at least `2`. -/
theorem two_le_iterate_mersenne {j k : ℕ} (hk : 2 ≤ k) (hj : j ≤ k) :
    2 ≤ shortcutStep^[j] (2 ^ k - 1) := by
  rw [iterate_mersenne hj]
  have h1 : 1 ≤ 2 ^ (k - j) := Nat.one_le_two_pow
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · have h4 : 2 ^ 2 ≤ 2 ^ (k - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have h := Nat.mul_le_mul h3 h4
    omega
  · have h3 : 3 ^ 1 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj0
    have h := Nat.mul_le_mul h3 h1
    omega

/-- If `2^k - 1`, `k ≥ 2`, reaches `1` at time `j`, then `2^k (3^k - 1) ≤ 2^j`. -/
theorem two_pow_mul_le_of_reach {j k : ℕ} (hk : 2 ≤ k)
    (h : shortcutStep^[j] (2 ^ k - 1) = 1) : 2 ^ k * (3 ^ k - 1) ≤ 2 ^ j := by
  have hjk : k ≤ j := by
    by_contra hlt
    have h2 := two_le_iterate_mersenne hk (le_of_lt (not_le.1 hlt))
    omega
  have e := iterate_mersenne (le_refl k)
  rw [Nat.sub_self, pow_zero, mul_one] at e
  have h1 : shortcutStep^[j - k] (3 ^ k - 1) = 1 := by
    rw [← e, ← Function.iterate_add_apply, Nat.sub_add_cancel hjk]
    exact h
  have h2 := le_two_pow_of_shortcutIterate_eq_one h1
  calc 2 ^ k * (3 ^ k - 1) ≤ 2 ^ k * 2 ^ (j - k) := Nat.mul_le_mul_left _ h2
    _ = 2 ^ j := by rw [← pow_add, Nat.add_sub_cancel' hjk]

/-- `8^k ≤ (3^k - 1)^2` for `k ≥ 2`, with `3^k - 1` written as `a`. -/
theorem eight_pow_le {k : ℕ} (hk : 2 ≤ k) : ∀ a : ℕ, 3 ^ k = a + 1 → 8 ^ k ≤ a ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro a ha
    have h8 : a = 8 := by omega
    subst h8
    norm_num
  | succ k hk ih =>
    intro b hb
    have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
    obtain ⟨a, ha⟩ : ∃ a, 3 ^ k = a + 1 := ⟨3 ^ k - 1, by omega⟩
    have h := ih a ha
    have e : b = 3 * a + 2 := by
      rw [pow_succ] at hb
      omega
    rw [e, pow_succ 8 k]
    nlinarith [h, Nat.zero_le (a ^ 2), Nat.zero_le a]

/-- If `2^k - 1`, `k ≥ 2`, reaches `1` at time `j`, then `5 k ≤ 2 j`. -/
theorem five_mul_le_of_reach {j k : ℕ} (hk : 2 ≤ k)
    (h : shortcutStep^[j] (2 ^ k - 1) = 1) : 5 * k ≤ 2 * j := by
  have h1 := two_pow_mul_le_of_reach hk h
  have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a, 3 ^ k = a + 1 := ⟨3 ^ k - 1, by omega⟩
  have h8 := eight_pow_le hk a ha
  have ea : 3 ^ k - 1 = a := by omega
  rw [ea] at h1
  have h2 : (2 ^ k * a) ^ 2 ≤ (2 ^ j) ^ 2 := Nat.pow_le_pow_left h1 2
  have e5 : 5 * k = k * 2 + 3 * k := by omega
  have h5 : 2 ^ (5 * k) ≤ 2 ^ (2 * j) := by
    calc 2 ^ (5 * k) = 2 ^ (k * 2 + 3 * k) := by rw [e5]
      _ = (2 ^ k) ^ 2 * (2 ^ 3) ^ k := by rw [pow_add, pow_mul, pow_mul]
      _ = (2 ^ k) ^ 2 * 8 ^ k := by norm_num
      _ ≤ (2 ^ k) ^ 2 * a ^ 2 := Nat.mul_le_mul_left _ h8
      _ = (2 ^ k * a) ^ 2 := (mul_pow _ _ _).symm
      _ ≤ (2 ^ j) ^ 2 := h2
      _ = 2 ^ (2 * j) := by rw [← pow_mul, Nat.mul_comm j 2]
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h5

end CollatzConjecture.MersenneTotalStopping
