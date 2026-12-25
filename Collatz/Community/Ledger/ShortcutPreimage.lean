import Mathlib
import Collatz.Community.Ledger.FourXPlusOneChain

/-! # Preimages of the shortcut map

`T y = n` iff `y = 2n` or `y` is odd with `3y + 1 = 2n`; an odd preimage exists iff
`n ≡ 2 (mod 3)`, and then it is `y = (2n - 1)/3`.  Since `y ≤ 2 T y`, every `k`-step preimage
of `n` is at most `2^k n`, so the backward tree of `n` has finitely many nodes at each depth. -/

namespace CollatzConjecture
namespace ShortcutPreimage


open OddRunValuation FourXPlusOneChain

theorem eq_iff (y n : ℕ) :
    shortcutStep y = n ↔ y = 2 * n ∨ (y % 2 = 1 ∧ 3 * y + 1 = 2 * n) := by
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [shortcut_even h]; omega
  · rw [shortcut_odd (Nat.odd_iff.mpr h)]; omega

/-- An odd preimage exists exactly when `n ≡ 2 (mod 3)`. -/
theorem exists_odd_iff (n : ℕ) :
    (∃ y, y % 2 = 1 ∧ shortcutStep y = n) ↔ n % 3 = 2 := by
  constructor
  · rintro ⟨y, hy, h⟩
    rw [eq_iff] at h
    omega
  · intro h
    refine ⟨(2 * n - 1) / 3, by omega, ?_⟩
    rw [eq_iff]; omega

/-- The odd preimage is unique. -/
theorem odd_unique {y y' n : ℕ} (hy : y % 2 = 1) (hy' : y' % 2 = 1)
    (h : shortcutStep y = n) (h' : shortcutStep y' = n) : y = y' := by
  rw [eq_iff] at h h'; omega

theorem le_two_mul (y : ℕ) : y ≤ 2 * shortcutStep y := by
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [shortcut_even h]; omega
  · rw [shortcut_odd (Nat.odd_iff.mpr h)]; omega

/-- Every `k`-step preimage of `n` is at most `2^k n`. -/
theorem le_pow_mul_iterate (y : ℕ) : ∀ k, y ≤ 2 ^ k * shortcutStep^[k] y
  | 0 => by simp
  | k + 1 => by
    have ih := le_pow_mul_iterate y k
    have h := le_two_mul (shortcutStep^[k] y)
    rw [Function.iterate_succ_apply', pow_succ]
    calc y ≤ 2 ^ k * shortcutStep^[k] y := ih
      _ ≤ 2 ^ k * (2 * shortcutStep (shortcutStep^[k] y)) := Nat.mul_le_mul_left _ h
      _ = 2 ^ k * 2 * shortcutStep (shortcutStep^[k] y) := by ring

/-- The depth-`k` backward set of `n` is finite: it lies in `[0, 2^k n]`. -/
theorem preimage_subset (n k : ℕ) :
    {y | shortcutStep^[k] y = n} ⊆ Set.Iic (2 ^ k * n) := by
  intro y hy
  have := le_pow_mul_iterate y k
  rw [Set.mem_setOf_eq.mp hy] at this
  exact this

theorem preimage_finite (n k : ℕ) : {y | shortcutStep^[k] y = n}.Finite :=
  (Set.finite_Iic _).subset (preimage_subset n k)

end ShortcutPreimage
end CollatzConjecture
