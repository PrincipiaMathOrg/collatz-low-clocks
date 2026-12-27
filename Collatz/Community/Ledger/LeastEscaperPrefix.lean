import Mathlib
import Collatz.Community.Ledger.CylinderBlockMoments
import Collatz.Community.Ledger.ShortWordCollision

/-!
# Eventual descent on odd-light prefixes, and the odd-heavy prefix of a least escaper

`T = shortcutStep`. If `3^(oddCount t x) < 2^t` and `8^t ≤ x` then `T^t x < x`
(from the cylinder form `T^t (b + 2^t s) = T^t b + 3^J s` and `T^t b ≤ 2^t b`).
Consequently a least positive start `a` failing any `T`-invariant property has
`2^t ≤ 3^(oddCount t a)` for every `t` with `8^t ≤ a`: its first `⌊log₈ a⌋` steps are at least
`log₃ 2 ≈ 63.1%` odd.
-/

namespace CollatzConjecture.LeastEscaperPrefix

open Function CollatzConjecture.SignedPrefixGate

theorem step_le (y : ℕ) : shortcutStep y ≤ 2 * y := by
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [TenHalvingMerger.step_of_even h]; omega
  · rw [TenHalvingMerger.step_of_odd h]; omega

theorem iter_le : ∀ (t b : ℕ), shortcutStep^[t] b ≤ 2 ^ t * b
  | 0, b => by simp
  | t + 1, b => by
    rw [iterate_succ_apply]
    calc shortcutStep^[t] (shortcutStep b) ≤ 2 ^ t * shortcutStep b := iter_le t _
      _ ≤ 2 ^ t * (2 * b) := Nat.mul_le_mul_left _ (step_le b)
      _ = 2 ^ (t + 1) * b := by ring

theorem step_pos {y : ℕ} (hy : 0 < y) : 0 < shortcutStep y := by
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [TenHalvingMerger.step_of_even h]; omega
  · rw [TenHalvingMerger.step_of_odd h]; omega

theorem iter_pos : ∀ (t : ℕ) {y : ℕ}, 0 < y → 0 < shortcutStep^[t] y
  | 0, _, hy => by simpa using hy
  | t + 1, _, hy => by rw [iterate_succ_apply]; exact iter_pos t (step_pos hy)

/-- **Eventual descent.** An odd-light prefix (`3^J < 2^t`) of a start `x ≥ 8^t` descends. -/
theorem descent (t x : ℕ) (h3 : 3 ^ (oddCount t x) < 2 ^ t) (hx : 8 ^ t ≤ x) :
    shortcutStep^[t] x < x := by
  have hx' : x = x % 2 ^ t + 2 ^ t * (x / 2 ^ t) := (Nat.mod_add_div x (2 ^ t)).symm
  have hJ : oddCount t (x % 2 ^ t) = oddCount t x := ShortWordCollision.oddCount_mod t x
  have key := CylinderBlockMoments.cyl_affine t (x % 2 ^ t) (x / 2 ^ t)
  rw [← hx', hJ] at key
  have hb := iter_le t (x % 2 ^ t)
  have hmod : x % 2 ^ t < 2 ^ t := Nat.mod_lt _ (by positivity)
  have h44 : 2 ^ t * 2 ^ t = 4 ^ t := by rw [← mul_pow]; norm_num
  have h1 : 2 ^ t * (x % 2 ^ t) < 4 ^ t := by
    rw [← h44]; exact mul_lt_mul_of_pos_left hmod (by positivity)
  have hs : 4 ^ t ≤ x / 2 ^ t := by
    rw [Nat.le_div_iff_mul_le (by positivity), ← mul_pow]; norm_num; exact hx
  have h2 : 3 ^ (oddCount t x) * (x / 2 ^ t) + x / 2 ^ t ≤ 2 ^ t * (x / 2 ^ t) := by
    have := Nat.mul_le_mul_right (x / 2 ^ t) (Nat.lt_iff_add_one_le.mp h3)
    rwa [add_mul, one_mul] at this
  rw [key]
  clear key hJ h3 hx h44 hmod
  generalize shortcutStep^[t] (x % 2 ^ t) = A at *
  generalize 3 ^ (oddCount t x) * (x / 2 ^ t) = P at *
  generalize 2 ^ t * (x / 2 ^ t) = Q at *
  generalize 2 ^ t * (x % 2 ^ t) = B at *
  generalize x / 2 ^ t = s at *
  generalize x % 2 ^ t = b at *
  generalize (4 : ℕ) ^ t = C at *
  omega

theorem inv_iter {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (t n : ℕ), P n ↔ P (shortcutStep^[t] n)
  | 0, n => by simp
  | t + 1, n => by rw [iterate_succ_apply, inv n]; exact inv_iter inv t _

/-- **Least escaper.** A least positive start outside a `T`-invariant property has an odd-heavy
prefix: `2^t ≤ 3^(oddCount t a)` whenever `8^t ≤ a`. -/
theorem least_heavy {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a : ℕ}
    (ha : 0 < a) (hna : ¬ P a) (hmin : ∀ y, 0 < y → y < a → P y) (t : ℕ) (ht : 8 ^ t ≤ a) :
    2 ^ t ≤ 3 ^ (oddCount t a) := by
  by_contra h
  have hlt := descent t a (not_le.mp h) ht
  exact hna ((inv_iter inv t a).mpr (hmin _ (iter_pos t ha) hlt))

end CollatzConjecture.LeastEscaperPrefix
