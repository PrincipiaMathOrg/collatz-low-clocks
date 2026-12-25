import Mathlib
import Collatz.Community.Ledger.OddRunDivisibility
import Collatz.Community.Ledger.CycleOddStepsTwoPow26

/-! # Circuits: cycles with one odd run

A *circuit* (Steiner 1977) is a shortcut cycle through `x` made of `r` odd steps followed by `s`
even steps: `T^i x` odd for `i < r`, `T^(r+i) x` even for `i < s`, and `T^(r+s) x = x`.
* `even_run`: `s` even steps from `y` give `y = 2^s T^s y`.
* `circuit_eq`: writing `x + 1 = 2^r c` (`OddRunDivisibility`), `T^r x = 3^r c - 1`, and the even
  run returns `2^s x = 3^r c - 1`; hence `(x + 1)(2^(r+s) - 3^r) = 2^r (2^s - 1)`.
* `circuit_gap`: a circuit avoiding `1` has every point above `2^26`
  (`CycleOddStepsTwoPow26.points_gt`), so `2^26 (2^(r+s) - 3^r) < 2^(r+s)`: `3^r` must lie
  within a factor `1 - 2^(-26)` of `2^(r+s)`. -/

namespace CollatzConjecture.CircuitEquation



open CollatzConjecture

theorem even_run : ∀ (s y : ℕ), (∀ i < s, shortcutStep^[i] y % 2 = 0) →
    y = 2 ^ s * shortcutStep^[s] y
  | 0, y, _ => by simp
  | s + 1, y, h => by
    have hy : y % 2 = 0 := by simpa using h 0 (by omega)
    have ih := even_run s (shortcutStep y) fun i hi => by
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ s) 2, mul_assoc, ← ih,
      shortcutStep_of_mod_two_eq_zero hy]
    omega

theorem circuit_eq {x r s : ℕ} (hodd : ∀ i < r, shortcutStep^[i] x % 2 = 1)
    (heven : ∀ i < s, shortcutStep^[r + i] x % 2 = 0) (hc : shortcutStep^[r + s] x = x) :
    ((x : ℤ) + 1) * (2 ^ (r + s) - 3 ^ r) = 2 ^ r * (2 ^ s - 1) := by
  obtain ⟨c, hcx⟩ := OddRunDivisibility.dvd_of_odd_run r x hodd
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp at hcx
    · exact h
  have hx : x = 2 ^ r * c - 1 := by omega
  have hr : shortcutStep^[r] x = 3 ^ r * c - 1 := by
    rw [hx, shortcutIterate_two_pow_mul_sub_one]
  have hs := even_run s (shortcutStep^[r] x) fun i hi => by
    rw [← Function.iterate_add_apply, add_comm]; exact heven i hi
  rw [← Function.iterate_add_apply, add_comm s r, hc, hr] at hs
  have h3 : 1 ≤ 3 ^ r * c := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hz : ((3 ^ r * c - 1 : ℕ) : ℤ) = 3 ^ r * c - 1 := by push_cast [h3]; ring
  have hz' : ((x : ℤ) + 1) = 2 ^ r * c := by exact_mod_cast hcx
  have hs' : ((3 ^ r * c - 1 : ℕ) : ℤ) = 2 ^ s * x := by exact_mod_cast hs
  rw [hz] at hs'
  rw [hz', pow_add]
  have hx' : (x : ℤ) = 2 ^ r * c - 1 := by linarith
  rw [hx'] at hs'
  linear_combination (-(2 : ℤ) ^ r) * hs'

/-- A circuit that avoids `1` has `2^26 (2^(r+s) - 3^r) < 2^(r+s)`. -/
theorem circuit_gap {x r s : ℕ} (hx : 0 < x) (hk : 0 < r + s)
    (hodd : ∀ i < r, shortcutStep^[i] x % 2 = 1)
    (heven : ∀ i < s, shortcutStep^[r + i] x % 2 = 0) (hc : shortcutStep^[r + s] x = x)
    (h1 : ∀ a < r + s, shortcutStep^[a] x ≠ 1) :
    (2 : ℤ) ^ 26 * (2 ^ (r + s) - 3 ^ r) < 2 ^ (r + s) := by
  have hgt := CycleOddStepsTwoPow26.points_gt hk hx hc h1 0
  simp only [Function.iterate_zero, id] at hgt
  have he := circuit_eq hodd heven hc
  have hgt' : (67108864 : ℤ) < x := by exact_mod_cast hgt
  have hpos : (0 : ℤ) < 2 ^ (r + s) - 3 ^ r := by
    rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      have h3 : (2 : ℤ) ^ r ≠ 3 ^ r := by
        intro h
        have h' : (2 : ℕ) ^ r = 3 ^ r := by exact_mod_cast h
        have : r ≠ 0 := by omega
        have := Nat.pow_lt_pow_left (by norm_num : 2 < 3) this
        omega
      have h0 : ((x : ℤ) + 1) * (2 ^ r - 3 ^ r) = 0 := by simpa using he
      rcases mul_eq_zero.1 h0 with h4 | h4
      · linarith
      · exact absurd (sub_eq_zero.1 h4) h3
    · have h2 : (0 : ℤ) < 2 ^ r * (2 ^ s - 1) := by
        have : (1 : ℤ) < 2 ^ s := one_lt_pow₀ (by norm_num) (by omega)
        have : (0 : ℤ) < 2 ^ r := by positivity
        nlinarith
      rw [← he] at h2
      exact pos_of_mul_pos_right h2 (by linarith)
  have h2r : (0 : ℤ) < 2 ^ r := by positivity
  have hle : (2 : ℤ) ^ r * (2 ^ s - 1) < 2 ^ r * 2 ^ s := by nlinarith
  rw [← pow_add] at hle
  calc (2 : ℤ) ^ 26 * (2 ^ (r + s) - 3 ^ r) = 67108864 * (2 ^ (r + s) - 3 ^ r) := by norm_num
    _ < ((x : ℤ) + 1) * (2 ^ (r + s) - 3 ^ r) := by nlinarith
    _ = 2 ^ r * (2 ^ s - 1) := he
    _ < 2 ^ (r + s) := hle

end CollatzConjecture.CircuitEquation
