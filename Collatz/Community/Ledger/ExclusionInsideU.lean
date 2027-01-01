import Mathlib

/-!
# (a)-(c) exclusion inside U: abstract cores (n-242acd09b4)

Formalizes the checkable cores of the three exclusions, as corrected
by n-18cf260975 (integer ball centres exist; the retracted
approximation claim is not formalized):

(a) Haar bound arithmetic: `1 / (1 - (1/3)^(2P)) < 3` for `P ≥ 1`,
    so `3^-L / (1 - 3^(-2P)) < 3^-(L-1)` at the level of the
    scalar factor.
(b) Odd numerator: for odd `A` and `k ≥ 1`, `A * 2^k - 1` is odd,
    hence not divisible by `2`; so no power of `2` cancels from
    the denominator of `F(j)`. (Exact check: the stated
    `A = 7*2^199 - 3^130*2416530168453` is odd, and negative.)
(c) Irrationality core: an odd integer `m > 1` has no positive
    power equal to a power of `2`.

The 3-adic ball/Haar setup, the licence identification, and both
row-314 callbacks are unproved inputs. Conditional interface.
-/

namespace CollatzConjecture.ExclusionInsideU

/-- (a) Scalar Haar factor bound. -/
theorem haar_factor_lt_three {P : ℕ} (hP : 1 ≤ P) :
    1 / (1 - (1 / 3 : ℚ) ^ (2 * P)) < 3 := by
  have h1 : (1 / 3 : ℚ) ^ (2 * P) ≤ 1 / 9 := by
    have h2 : (1 / 3 : ℚ) ^ (2 * P) ≤ (1 / 3) ^ 2 := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      omega
    norm_num at h2 ⊢
    linarith
  have h3 : (0 : ℚ) < 1 - (1 / 3) ^ (2 * P) := by linarith
  rw [div_lt_iff₀ h3]
  nlinarith

/-- The stated constant `A` is odd. -/
theorem A_odd : Odd (7 * 2 ^ 199 - 3 ^ 130 * 2416530168453 : ℤ) := by
  decide

/-- (b) Odd numerator: `A * 2^k - 1` is odd for `k ≥ 1`. -/
theorem numerator_odd {A : ℤ} {k : ℕ} (hk : 1 ≤ k) :
    Odd (A * 2 ^ k - 1) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rw [hm, pow_succ]
  use A * 2 ^ m - 1
  ring

theorem numerator_not_even {A : ℤ} {k : ℕ} (hk : 1 ≤ k) :
    ¬ (2 : ℤ) ∣ A * 2 ^ k - 1 := by
  intro h
  have hodd := numerator_odd (A := A) hk
  obtain ⟨t, ht⟩ := hodd
  obtain ⟨s, hs⟩ := h
  omega

/-- (c) No positive power of an odd `m > 1` is a power of two. -/
theorem odd_pow_ne_two_pow {m : ℕ} (hm : Odd m) (hm1 : 1 < m)
    {a b : ℕ} (hb : 1 ≤ b) : m ^ b ≠ 2 ^ a := by
  intro h
  have hodd : Odd (m ^ b) := hm.pow
  rcases Nat.eq_zero_or_pos a with ha | ha
  · rw [ha, pow_zero] at h
    have : 1 < m ^ b := Nat.one_lt_pow (by omega : b ≠ 0) hm1
    omega
  · obtain ⟨c, hc⟩ : ∃ c : ℕ, a = c + 1 := ⟨a - 1, by omega⟩
    rw [hc, pow_succ] at h
    obtain ⟨t, ht⟩ := hodd
    omega

end CollatzConjecture.ExclusionInsideU
