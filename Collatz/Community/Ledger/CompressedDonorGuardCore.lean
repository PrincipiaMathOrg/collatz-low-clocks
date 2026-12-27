import Mathlib

namespace CompressedDonorGuard

theorem fraction_tiny :
    (0 : ℚ) < 1 / 3 ^ 3026 ∧ (1 : ℚ) / 3 ^ 3026 < 1 / 10 ^ 1000 ∧
    (1 : ℚ) / 3 ^ 3026 < 1 / 3 ^ 72 := by
  have h1 : (10 : ℚ) ^ 1000 < 3 ^ 3026 := by
    have h2 : (10 : ℚ) ^ 1200 ≤ 3 ^ 3000 := by
      have h3 : (10 : ℚ) ^ 4 ≤ 3 ^ 10 := by norm_num
      calc (10 : ℚ) ^ 1200 = (10 ^ 4) ^ 300 := by rw [← pow_mul]
        _ ≤ (3 ^ 10) ^ 300 := by gcongr
        _ = 3 ^ 3000 := by rw [← pow_mul]
    have h4 : (10 : ℚ) ^ 1000 < 10 ^ 1200 := by
      apply pow_lt_pow_right₀ (by norm_num) (by norm_num)
    have h5 : (3 : ℚ) ^ 3000 ≤ 3 ^ 3026 := by
      apply pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact lt_of_lt_of_le h4 (le_trans h2 h5)
  have h6 : (3 : ℚ) ^ 72 < 3 ^ 3026 := by
    apply pow_lt_pow_right₀ (by norm_num) (by norm_num)
  refine ⟨by positivity, ?_, ?_⟩
  · apply one_div_lt_one_div_of_lt (by positivity) h1
  · apply one_div_lt_one_div_of_lt (by positivity) h6

theorem fee_exponent_bounds {s e : ℕ} (hs : 46 ≤ s) (he : 72 ≤ e) :
    2 ^ 46 ≤ 2 ^ s ∧ 3 ^ 72 ≤ 3 ^ e ∧ 46 + 72 ≤ s + e ∧
    2 ^ 46 * 3 ^ 72 ≤ 2 ^ s * 3 ^ e := by
  refine ⟨Nat.pow_le_pow_right (by norm_num) hs,
    Nat.pow_le_pow_right (by norm_num) he, by omega, ?_⟩
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hs)
    (Nat.pow_le_pow_right (by norm_num) he)

theorem guard_package {s e : ℕ} {sourceDeep shieldOnly feeForces : Prop}
    (hvacuous : ¬ sourceDeep) (hshield : shieldOnly)
    (hfee : feeForces → 46 ≤ s ∧ 72 ≤ e) (hforce : feeForces) :
    ¬ sourceDeep ∧ shieldOnly ∧ 46 ≤ s ∧ 72 ≤ e ∧
    (1 : ℚ) / 3 ^ 3026 < 1 / 10 ^ 1000 ∧
    2 ^ 46 * 3 ^ 72 ≤ 2 ^ s * 3 ^ e := by
  obtain ⟨hs, he⟩ := hfee hforce
  exact ⟨hvacuous, hshield, hs, he, fraction_tiny.2.1,
    (fee_exponent_bounds hs he).2.2.2⟩

end CompressedDonorGuard
