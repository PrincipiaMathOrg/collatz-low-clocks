import Collatz.Community.Ledger.PairedHalvingOne

/-!
# Odd t near the 2-adic point -1/3: the receiver one shell lower

Take 3t + 1 = 2^(k+3) w with w odd, so t lies on the shell of index k+3 around -1/3, where the
arm t falls to 0 and the arm 9t+2 = 2^(k+3) (3w) - 1 follows the fixed point -1. The receiver
v with 3v + 1 = 2^(k+1) w lies on the shell of index k+1:

* T^3 t = T v = 2^k w (clocks 3, 1);
* T^(k+3) (9t+2) = 3^(k+4) w - 1 and T^(k+1) (9v+2) = 3^(k+2) w - 1.

So v pays t as soon as the orbits of 3^(k+4) w - 1 and 3^(k+2) w - 1 meet above 2 with the second
at most one step later. The clock on the arm 9t+2 is k+3+s1: it grows with the shell and with w.
In the accompanying computation, fixed clocks up to K+7 cover none of the shells of index
K = 5, ..., 13 (64 subclasses each).
-/

namespace CollatzConjecture.PairedOddThird

open Function PairedHalvingOne

/-- An odd n with 3n + 1 = 2^(j+1) m reaches m after j + 1 steps. -/
theorem drop (j m n : ℕ) (h : 3 * n + 1 = 2 ^ (j + 1) * m) :
    shortcutStep^[j + 1] n = m := by
  have odd : n % 2 = 1 := by
    rcases Nat.even_or_odd' n with ⟨c, rfl | rfl⟩
    · exfalso
      have : (2 ^ (j + 1) * m) % 2 = 0 := by
        rw [pow_succ, mul_comm (2 ^ j) 2, mul_assoc, Nat.mul_mod_right]
      omega
    · omega
  obtain ⟨c, rfl⟩ : ∃ c, n = 2 * c + 1 := ⟨n / 2, by omega⟩
  rw [iterate_succ_apply, shortcutStep_two_mul_add_one,
    show 3 * c + 2 = 2 ^ j * m by
      have : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by ring
      omega,
    shortcutIterate_two_pow_mul]

/-- **The receiver one shell lower at -1/3.** -/
theorem third (k w t v s₁ s₂ : ℕ) (ht : 3 * t + 1 = 2 ^ (k + 3) * w)
    (hv : 3 * v + 1 = 2 ^ (k + 1) * w) (big : 2 < 2 ^ k * w)
    (meet : shortcutStep^[s₁] (3 ^ (k + 4) * w - 1) = shortcutStep^[s₂] (3 ^ (k + 2) * w - 1))
    (lag : s₂ ≤ s₁ + 1) (high : 2 < shortcutStep^[s₁] (3 ^ (k + 4) * w - 1)) : Paid t := by
  have w0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · simp at big
    · exact h
  have v0 : 0 < v := by
    rcases Nat.eq_zero_or_pos v with rfl | h
    · exfalso
      have : (2 ^ (k + 1) * w) % 2 = 0 := by
        rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc, Nat.mul_mod_right]
      omega
    · exact h
  have tarm : shortcutStep^[3] t = 2 ^ k * w :=
    drop 2 (2 ^ k * w) t (by rw [ht]; ring)
  have varm : shortcutStep^[1] v = 2 ^ k * w :=
    drop 0 (2 ^ k * w) v (by rw [hv]; ring)
  have nt : shortcutStep^[k + 3] (9 * t + 2) = 3 ^ (k + 4) * w - 1 := by
    rw [show 9 * t + 2 = 2 ^ (k + 3) * (3 * w) - 1 by
          rw [show 2 ^ (k + 3) * (3 * w) = 3 * (2 ^ (k + 3) * w) by ring, ← ht]; omega,
      shortcutIterate_two_pow_mul_sub_one, show 3 ^ (k + 3) * (3 * w) = 3 ^ (k + 4) * w by ring]
  have nv : shortcutStep^[k + 1] (9 * v + 2) = 3 ^ (k + 2) * w - 1 := by
    rw [show 9 * v + 2 = 2 ^ (k + 1) * (3 * w) - 1 by
          rw [show 2 ^ (k + 1) * (3 * w) = 3 * (2 ^ (k + 1) * w) by ring, ← hv]; omega,
      shortcutIterate_two_pow_mul_sub_one, show 3 ^ (k + 1) * (3 * w) = 3 ^ (k + 2) * w by ring]
  refine ⟨v, v0, Or.inl ⟨⟨3, 1, by omega, by rw [tarm, varm], by rw [tarm]; exact big⟩,
    ⟨s₁ + (k + 3), s₂ + (k + 1), by omega, ?_, ?_⟩⟩⟩
  · rw [iterate_add_apply, nt, meet, iterate_add_apply, nv]
  · rw [iterate_add_apply, nt]; exact high

#print axioms drop
#print axioms third

end CollatzConjecture.PairedOddThird
