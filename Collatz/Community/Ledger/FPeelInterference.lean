import Mathlib

namespace FPeelInterference

/-- Abstract f-peel interference: adding a term divisible by `2^(f+1)`
to an odd multiple of `2^f` gives an odd multiple of `2^f`.
This is the valuation step behind `f_i < L-12 → e_i = f_i`
(notes n-953b5c1046, n-fc61277325), stated without census data. -/
theorem interference_factor (a k f : ℕ) :
    (2 * a + 1) * 2 ^ f + 2 ^ (f + 1) * k = (2 * (a + k) + 1) * 2 ^ f := by
  ring

/-- Uniqueness of the exponent in an odd-times-power-of-two factorisation. -/
theorem exponent_unique {a b e f : ℕ} (h : (2 * a + 1) * 2 ^ e = (2 * b + 1) * 2 ^ f) :
    e = f := by
  rcases lt_trichotomy e f with hlt | heq | hgt
  · exfalso
    obtain ⟨d, hd⟩ : ∃ d, f = e + d + 1 := ⟨f - e - 1, by omega⟩
    rw [hd, pow_add, pow_succ] at h
    have h2 : (2 * a + 1) = (2 * b + 1) * (2 ^ d * 2) := by
      have hpos : (0 : ℕ) < 2 ^ e := pow_pos (by norm_num) e
      apply Nat.mul_right_cancel hpos
      calc (2 * a + 1) * 2 ^ e = (2 * b + 1) * 2 ^ f := by
            rw [hd]; convert h using 2; ring
        _ = ((2 * b + 1) * (2 ^ d * 2)) * 2 ^ e := by rw [hd]; ring
    have hmod := congrArg (fun n : ℕ => n % 2) h2
    simp [Nat.mul_mod, Nat.add_mod] at hmod
  · exact heq
  · exfalso
    obtain ⟨d, hd⟩ : ∃ d, e = f + d + 1 := ⟨e - f - 1, by omega⟩
    rw [hd, pow_add, pow_succ] at h
    have h2 : (2 * a + 1) * (2 ^ d * 2) = (2 * b + 1) := by
      have hpos : (0 : ℕ) < 2 ^ f := pow_pos (by norm_num) f
      apply Nat.mul_right_cancel hpos
      calc ((2 * a + 1) * (2 ^ d * 2)) * 2 ^ f
          = (2 * a + 1) * 2 ^ e := by rw [hd]; ring
        _ = (2 * b + 1) * 2 ^ f := by rw [hd]; convert h using 2; ring
    have hmod := congrArg (fun n : ℕ => n % 2) h2
    simp [Nat.mul_mod, Nat.add_mod] at hmod

/-- Interference conclusion: if the hit remainder has odd factorisation
with exponent `e`, and the f-peel remainder has exponent `f` below the
2-adic valuation of the added term, then `e = f`. -/
theorem interference_exponent {a b k e f : ℕ}
    (h : (2 * b + 1) * 2 ^ e = (2 * a + 1) * 2 ^ f + 2 ^ (f + 1) * k) :
    e = f := by
  rw [interference_factor] at h
  exact exponent_unique h

/-- The resulting length bound in arithmetic form: `e₀ = L - 1`,
`e₀ = f₀` (interference at the top) forces `L ≤ f₀ + 12`
whenever the interference hypothesis `f₀ < L - 12` would otherwise hold
with the oa7 offset 12.  Stated contrapositively as in the note. -/
theorem length_le_of_top_interference {L f0 : ℕ} (hL : 12 ≤ L)
    (h : L - 1 = f0) : L ≤ f0 + 12 := by omega

theorem top_exponent_ne_of_long {L f0 : ℕ} (h : f0 + 12 < L) :
    L - 1 ≠ f0 := by omega

/-- q0 top identity from n-fc61277325, exact rational arithmetic:
`α₈q₀ - 3α₇ = -6305/4096` for `α₈q₀ = 6433/4096`, `α₇ = 2123/2048`. -/
theorem q0_top_identity :
    (6433 : ℚ) / 4096 - 3 * (2123 / 2048) = -6305 / 4096 := by norm_num

/-- Normalised same-L construction algebra: if `S8 = P8 + 3*T`,
`S7 = P7 + T` and the top identity holds, then `S8 - 3*S7` is the
top constant, independent of the tail `T`. -/
theorem same_L_tail_cancel (P8 P7 T : ℚ)
    (h : P8 - 3 * P7 = -6305 / 4096) :
    (P8 + 3 * T) - 3 * (P7 + T) = -6305 / 4096 := by
  linarith

/-- Rigid final-remainder construction arithmetic: a final remainder
`-2^(f0+2)` against a top term `2^(f0+2)` cancels exactly, which is the
algebraic core of the `L = f0 + 7` oa7 construction in the delegate
(the census/gap hypotheses themselves are not asserted here). -/
theorem rigid_cancel (f0 : ℕ) :
    (-(2 : ℤ) ^ (f0 + 2)) + 2 ^ (f0 + 2) = 0 := by ring

end FPeelInterference
