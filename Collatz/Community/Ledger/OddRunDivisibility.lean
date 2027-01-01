import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-! # Odd runs of the shortcut map

`odd_run_iff`: the first `r` shortcut steps from `x` are all odd steps exactly when
`2^r ∣ x + 1`. Forward: `x = 2y + 1` steps to `3(y + 1) - 1`, and `2^r` is coprime to `3`.
Backward: `shortcutIterate_two_pow_mul_sub_one` (`T^i (2^i c - 1) = 3^i c - 1`).
`two_pow_le_of_odd_run`: a run of `r` odd steps starts at `x ≥ 2^r - 1`; so in an orbit bounded
by `B` (for instance a cycle with maximum `B`) every odd run has `2^r ≤ B + 1`. -/

namespace CollatzConjecture.OddRunDivisibility



open CollatzConjecture

theorem dvd_of_odd_run : ∀ (r x : ℕ), (∀ i < r, shortcutStep^[i] x % 2 = 1) → 2 ^ r ∣ x + 1
  | 0, _, _ => by simp
  | r + 1, x, h => by
    have hx : x % 2 = 1 := by simpa using h 0 (by omega)
    obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 1 := ⟨x / 2, by omega⟩
    have ih := dvd_of_odd_run r (shortcutStep (2 * y + 1)) fun i hi => by
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    rw [shortcutStep_two_mul_add_one, show 3 * y + 2 + 1 = (y + 1) * 3 by ring] at ih
    have hc : Nat.Coprime (2 ^ r) 3 := Nat.Coprime.pow_left r (by norm_num)
    have := hc.dvd_of_dvd_mul_right ih
    rw [pow_succ, show 2 * y + 1 + 1 = (y + 1) * 2 by ring]
    exact Nat.mul_dvd_mul_right this 2

theorem odd_run_of_dvd {r x : ℕ} (h : 2 ^ r ∣ x + 1) : ∀ i < r, shortcutStep^[i] x % 2 = 1 := by
  intro i hi
  obtain ⟨c, hc⟩ := h
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp at hc
    · exact h
  have hx : x = 2 ^ i * (2 ^ (r - i) * c) - 1 := by
    rw [← mul_assoc, ← pow_add, show i + (r - i) = r by omega]
    omega
  rw [hx, shortcutIterate_two_pow_mul_sub_one]
  obtain ⟨d, hd⟩ : ∃ d, r - i = d + 1 := ⟨r - i - 1, by omega⟩
  rw [hd, pow_succ]
  have : 0 < 3 ^ i * (2 ^ d * 2 * c) := by positivity
  have e : 3 ^ i * (2 ^ d * 2 * c) = 2 * (3 ^ i * 2 ^ d * c) := by ring
  omega

/-- The first `r` shortcut steps from `x` are odd iff `2^r ∣ x + 1`. -/
theorem odd_run_iff (r x : ℕ) :
    (∀ i < r, shortcutStep^[i] x % 2 = 1) ↔ 2 ^ r ∣ x + 1 :=
  ⟨dvd_of_odd_run r x, odd_run_of_dvd⟩

theorem two_pow_le_of_odd_run {r x : ℕ} (h : ∀ i < r, shortcutStep^[i] x % 2 = 1) :
    2 ^ r ≤ x + 1 :=
  Nat.le_of_dvd (by omega) (dvd_of_odd_run r x h)

end CollatzConjecture.OddRunDivisibility
