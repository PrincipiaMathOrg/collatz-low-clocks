import Mathlib

/-!
Dyadic phase barrier family core arithmetic: for `s ≥ 2`,
`u_s = (3^s - 3)/2 > 1`, `3 ∣ (3^s - 3)` but `9 ∤ (3^s - 3)`
(the `v3(u_s) = 1` content at the level of `3^s - 3 = 2 u_s`), and
with `c_s = u_s - 2^h + 1`, `c_- = -3/2 - 2^h + 1`, the phases
`exp(2πi c_s 2^r / 3^s)` and `exp(2πi c_- 2^r / 3^s)` agree for
every `r ≥ 1`, since `c_s - c_- = 3^s / 2`.  The `t_s/f_s/B_s`
definitions and the `r = 0` term formula are not formalized here.
-/

namespace DyadicPhaseBarrier

/-- The barrier family parameter `u_s = (3^s - 3)/2` as a rational. -/
noncomputable def u (s : ℕ) : ℚ := ((3 : ℚ) ^ s - 3) / 2

theorem u_gt_one {s : ℕ} (hs : 2 ≤ s) : 1 < u s := by
  unfold u
  have h : (9 : ℚ) ≤ (3 : ℚ) ^ s := by
    calc (9 : ℚ) = (3 : ℚ) ^ 2 := by norm_num
    _ ≤ (3 : ℚ) ^ s := by
        apply pow_le_pow_right₀ (by norm_num) hs
  linarith

/-- `3 ∣ 3^s - 3` in ℤ for `s ≥ 1`. -/
theorem three_dvd {s : ℕ} (hs : 1 ≤ s) : (3 : ℤ) ∣ (3 : ℤ) ^ s - 3 := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  use (3 : ℤ) ^ t - 1
  rw [pow_succ]
  ring

/-- `9 ∤ 3^s - 3` in ℤ for `s ≥ 2`: exactly one factor of 3. -/
theorem nine_not_dvd {s : ℕ} (hs : 2 ≤ s) : ¬ (9 : ℤ) ∣ (3 : ℤ) ^ s - 3 := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  intro h
  have hfact : (3 : ℤ) ^ (t + 2) - 3 = 3 * ((3 : ℤ) ^ (t + 1) - 1) := by
    rw [pow_add, pow_succ]
    ring
  rw [hfact] at h
  have h3 : (3 : ℤ) ∣ (3 : ℤ) ^ (t + 1) - 1 := by
    have h' : (3 : ℤ) * 3 ∣ 3 * ((3 : ℤ) ^ (t + 1) - 1) := by
      convert h using 1
      norm_num
    exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp h'
  have hpow : (3 : ℤ) ∣ (3 : ℤ) ^ (t + 1) := dvd_pow_self 3 (by omega)
  have h1 : (3 : ℤ) ∣ 1 := by
    have := Int.dvd_sub hpow h3
    simpa using this
  norm_num at h1

/-- The two centres differ by exactly `3^s / 2`. -/
theorem centre_sub (s h : ℕ) :
    (u s - (2 : ℚ) ^ h + 1) - (-3 / 2 - (2 : ℚ) ^ h + 1) = (3 : ℚ) ^ s / 2 := by
  unfold u
  ring

/-- Phase equality for `r ≥ 1`:
`exp(2πi c_s 2^r / 3^s) = exp(2πi c_- 2^r / 3^s)`. -/
theorem phase_eq (s h r : ℕ) (hr : 1 ≤ r) :
    Complex.exp (2 * Real.pi * Complex.I
        * ((u s - (2 : ℚ) ^ h + 1 : ℚ) : ℂ) * (2 : ℂ) ^ r / (3 : ℂ) ^ s)
      = Complex.exp (2 * Real.pi * Complex.I
        * ((-3 / 2 - (2 : ℚ) ^ h + 1 : ℚ) : ℂ) * (2 : ℂ) ^ r / (3 : ℂ) ^ s) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have h3s : ((3 : ℚ) ^ s : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero s (by norm_num : (3 : ℚ) ≠ 0)
  have hexp : (2 * Real.pi * Complex.I
        * ((u s - (2 : ℚ) ^ h + 1 : ℚ) : ℂ) * (2 : ℂ) ^ (r' + 1) / (3 : ℂ) ^ s)
      = (2 * Real.pi * Complex.I
        * ((-3 / 2 - (2 : ℚ) ^ h + 1 : ℚ) : ℂ) * (2 : ℂ) ^ (r' + 1) / (3 : ℂ) ^ s)
        + (2 ^ r' : ℕ) * (2 * Real.pi * Complex.I) := by
    have hdiff : ((u s - (2 : ℚ) ^ h + 1 : ℚ) : ℂ)
        = ((-3 / 2 - (2 : ℚ) ^ h + 1 : ℚ) : ℂ) + ((3 : ℚ) ^ s / 2 : ℚ) := by
      have := centre_sub s h
      have h2 : (u s - (2 : ℚ) ^ h + 1)
          = (-3 / 2 - (2 : ℚ) ^ h + 1) + (3 : ℚ) ^ s / 2 := by linarith
      exact_mod_cast h2
    rw [hdiff]
    push_cast
    field_simp
    ring
  rw [hexp, Complex.exp_add]
  have hper : Complex.exp ((2 ^ r' : ℕ) * (2 * Real.pi * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul]
    simp [Complex.exp_two_pi_mul_I]
  rw [hper, mul_one]

end DyadicPhaseBarrier
