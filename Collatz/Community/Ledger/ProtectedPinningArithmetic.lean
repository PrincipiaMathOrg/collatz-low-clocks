import Collatz.Community.Ledger.ProtectedCrestMerger

namespace CollatzConjecture.ProtectedPinningArithmetic

/-- Pinning congruence: if 2^j*y = 3^D*n + s and 3^(k+1) ∣ n then
    2^j*y ≡ s [MOD 3^(D+k+1)] given 3^(D+k+1) ∣ 3^D*n. -/
theorem pinning_congr {j D k n y s : ℕ}
    (hpin : 2^j * y = 3^D * n + s)
    (hdvd : 3^(D+k+1) ∣ 3^D * n) :
    2^j * y ≡ s [MOD 3^(D+k+1)] := by
  rw [hpin]
  have h0 : 3^D * n ≡ 0 [MOD 3^(D+k+1)] := Nat.modEq_zero_iff_dvd.mpr hdvd
  have h1 := Nat.ModEq.add_right s h0
  simpa using h1

theorem dvd_of_v3 {D k n : ℕ} (hn : 3^(k+1) ∣ n) :
    3^(D+k+1) ∣ 3^D * n := by
  obtain ⟨m, hm⟩ := hn
  use m
  rw [hm]
  have hpow : (3:ℕ)^(D+k+1) = 3^D * 3^(k+1) := by
    rw [show D + k + 1 = D + (k + 1) from by omega, pow_add]
  rw [hpow, mul_assoc]

theorem door_gap : (0.0549:ℝ) > 0 ∧ (0.0549:ℝ) < 0.06 := by norm_num

end CollatzConjecture.ProtectedPinningArithmetic
