import Mathlib
import Collatz.Community.Ledger.AffineSync

/-! # Slope balance for synchronized affine progressions

Converse side of `AffineSync.sync`: if `x + A z` and `y + B z` synchronize on the class
`r mod 2^j` after `j` shortcut steps, the two slopes agree after those steps,
`A · shortcutSlope j (x + A r) = B · shortcutSlope j (y + B r)`.  For `A = G 3^a`, `B = G 3^b`
(`G > 0`) this pins the odd-step counts: `a + e = b + f` where the slopes are `3^e`, `3^f`. -/

namespace CollatzConjecture.AffineSyncSlope


open CollatzConjecture AffineSync

theorem slope_eq_three_pow : ∀ k n : ℕ, ∃ e, shortcutSlope k n = 3 ^ e
  | 0, _ => ⟨0, rfl⟩
  | k + 1, n => by
    obtain ⟨e, he⟩ := slope_eq_three_pow k (shortcutStep n)
    refine ⟨(if Even n then 0 else 1) + e, ?_⟩
    rw [shortcutSlope, he, pow_add]
    split_ifs <;> simp

/-- Synchronization on `r mod 2^j` forces equal slopes after `j` steps. -/
theorem slope_balance {x A y B r j : ℕ}
    (h : ∀ z : ℕ, shortcutStep^[j] (x + A * (r + 2 ^ j * z)) =
      shortcutStep^[j] (y + B * (r + 2 ^ j * z))) :
    A * shortcutSlope j (x + A * r) = B * shortcutSlope j (y + B * r) := by
  have e : ∀ (x A z : ℕ), x + A * (r + 2 ^ j * z) = (x + A * r) + 2 ^ j * (A * z) := by
    intro x A z; ring
  have h0 := h 0
  have h1 := h 1
  rw [e, shortcutIterate_add_pow, e y, shortcutIterate_add_pow] at h0 h1
  simp only [mul_zero, mul_one] at h0 h1
  rw [mul_comm A, mul_comm B]
  omega

/-- For slopes `G 3^a` and `G 3^b`, synchronization balances the odd-step counts. -/
theorem odd_count_balance {G a b x y r j : ℕ} (hG : 0 < G)
    (h : ∀ z : ℕ, shortcutStep^[j] (x + G * 3 ^ a * (r + 2 ^ j * z)) =
      shortcutStep^[j] (y + G * 3 ^ b * (r + 2 ^ j * z))) :
    ∃ e f, shortcutSlope j (x + G * 3 ^ a * r) = 3 ^ e ∧
      shortcutSlope j (y + G * 3 ^ b * r) = 3 ^ f ∧ a + e = b + f := by
  obtain ⟨e, he⟩ := slope_eq_three_pow j (x + G * 3 ^ a * r)
  obtain ⟨f, hf⟩ := slope_eq_three_pow j (y + G * 3 ^ b * r)
  refine ⟨e, f, he, hf, ?_⟩
  have hb := slope_balance h
  rw [he, hf, mul_assoc, mul_assoc, ← pow_add, ← pow_add] at hb
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) (Nat.eq_of_mul_eq_mul_left hG hb)

/-- Combined with `AffineSync.sync`: for odd `G` there is a synchronizing class, and on it
`a + e = b + f` for the odd-step counts `e`, `f` of the two progressions. -/
theorem sync_balanced (G a b x y : ℕ) (hG : G % 2 = 1) :
    ∃ r j, r < 2 ^ j ∧ ∃ e f, shortcutSlope j (x + G * 3 ^ a * r) = 3 ^ e ∧
      shortcutSlope j (y + G * 3 ^ b * r) = 3 ^ f ∧ a + e = b + f := by
  obtain ⟨r, j, hr, h⟩ := sync G a b x y hG
  exact ⟨r, j, hr, odd_count_balance (by omega) h⟩

end CollatzConjecture.AffineSyncSlope
