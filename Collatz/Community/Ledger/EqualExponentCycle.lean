import Mathlib
import Collatz.Community.Ledger.EqualExponentRun

/-! # Closed words with one repeated exponent

If every block of a closed odd word has the same exponent `a` (`2^a x_(j+1) = 3 x_j + 1`,
`x_L = x_0`, `L ≥ 1`), then `EqualExponentRun.run_D` gives `(2^(aL) - 3^L) D(x_0) = 0`, so
`(2^a - 3) x_0 = 1`: the word sits at the fixed point `1/(2^a - 3)`.  For a positive integer
start this forces `a = 2`, `x_0 = 1` (the trivial cycle). -/

namespace CollatzConjecture.EqualExponentCycle


open EqualExponentRun

theorem two_pow_ne_three_pow (a L : ℕ) (hL : 0 < L) : (2 : ℤ) ^ (a * L) ≠ 3 ^ L := by
  intro h
  have h' : (2 : ℕ) ^ (a * L) = 3 ^ L := by exact_mod_cast h
  have h3 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3) : Odd (3 ^ L))
  rcases Nat.eq_zero_or_pos (a * L) with h0 | h0
  · rw [h0, pow_zero] at h'
    have : 3 ≤ 3 ^ L := Nat.le_self_pow hL.ne' 3
    omega
  · have he : 2 ∣ 2 ^ (a * L) := dvd_pow_self 2 h0.ne'
    rw [h'] at he
    omega

/-- A closed equal-exponent word sits at the fixed point: `(2^a - 3) x_0 = 1`. -/
theorem fixed_point (a L : ℕ) (hL : 0 < L) (x : ℕ → ℤ)
    (h : ∀ j < L, 2 ^ a * x (j + 1) = 3 * x j + 1) (hcyc : x L = x 0) :
    (2 ^ a - 3) * x 0 = 1 := by
  have r := run_D a L x h
  rw [hcyc] at r
  have hz : ((2 : ℤ) ^ (a * L) - 3 ^ L) * D a (x 0) = 0 := by linear_combination r
  rcases mul_eq_zero.mp hz with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) (two_pow_ne_three_pow a L hL)
  · unfold D at h1; linarith

/-- **Only the trivial cycle.** A positive integer start forces `a = 2` and `x_0 = 1`. -/
theorem trivial (a L : ℕ) (hL : 0 < L) (x : ℕ → ℤ)
    (h : ∀ j < L, 2 ^ a * x (j + 1) = 3 * x j + 1) (hcyc : x L = x 0) (hx : 0 < x 0) :
    a = 2 ∧ x 0 = 1 := by
  have hf := fixed_point a L hL x h hcyc
  have hx1 : x 0 = 1 := Int.eq_one_of_mul_eq_one_right hx.le (by rw [mul_comm]; exact hf)
  rw [hx1, mul_one] at hf
  have h4 : (2 : ℕ) ^ a = 2 ^ 2 := by
    have : (2 : ℤ) ^ a = 2 ^ 2 := by linarith
    exact_mod_cast this
  exact ⟨Nat.pow_right_injective le_rfl h4, hx1⟩

end CollatzConjecture.EqualExponentCycle
