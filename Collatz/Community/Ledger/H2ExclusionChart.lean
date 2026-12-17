import Mathlib.Tactic

namespace H2ExclusionChart

theorem v_residue : (241335238965 + 3 ^ 25 * 1465) % 4096 = 0 := by norm_num
theorem index_residue : (1 + 8 * 1465) % 32768 = 11721 := by norm_num
theorem inverse_check : (3 ^ 25 * 2315) % 4096 = 1 := by norm_num

theorem v_mod_of_chart (v N q : ℕ) (hN : 10 ≤ N)
    (h : 241335238965 + 3 ^ 25 * v = 2 ^ (N + 11) * q) :
    v % 4096 = 1465 := by
  have hdvd : 4096 ∣ 2 ^ (N + 11) * q := by
    have hpow : 2 ^ (N + 11) = 4096 * 2 ^ (N - 1) := by
      have : N + 11 = 12 + (N - 1) := by omega
      rw [this, pow_add]
      norm_num
    rw [hpow]
    exact ⟨2 ^ (N - 1) * q, by ring⟩
  have hmod : (241335238965 + 3 ^ 25 * v) % 4096 = 0 := by
    rw [h]
    exact Nat.mod_eq_zero_of_dvd hdvd
  omega

end H2ExclusionChart
