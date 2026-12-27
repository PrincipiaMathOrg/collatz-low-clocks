import Mathlib

/- f-peel interference stage 2 (lean-03b8b20d0090), sources
n-953b5c1046 / n-fc61277325. Abstract core only: general odd-coefficient
interference (c odd, f < k implies c*2^k + odd*2^f = odd'*2^f, covering
oa7 Ca=2123*2^(L-12), oa8q0 Ca=6433*2^(L-13), oa8q1 Ca=10679*2^(L-14)
when the exponents are nonnegative), the three Ca formulas in Q, and the
two same-L top identities P8 - 3*P7 = -6305/4096 for gap types (2,2,2,...)
and (2,4), where P(offsets) = sum_i 3^i / 2^(offset_i).
NOT established: f-peel recursion, hit decomposition, constructions as
hits, census completeness, mu/Gamma. Abstract-conditional only. -/

namespace FPeelInterferenceStage2

theorem general_hit_exponent {c odd : ℤ} {k f : ℕ} (hc : Odd c)
    (hodd : Odd odd) (hf : f < k) :
    ∃ odd' : ℤ, Odd odd' ∧ c * 2 ^ k + odd * 2 ^ f = odd' * 2 ^ f := by
  refine ⟨c * 2 ^ (k - f) + odd, ?_, ?_⟩
  · have hpos : 1 ≤ k - f := by omega
    obtain ⟨j, hj⟩ : ∃ j, k - f = j + 1 := ⟨k - f - 1, by omega⟩
    rw [hj, pow_succ]
    obtain ⟨m, hm⟩ := hodd
    exact ⟨c * 2 ^ j + m, by rw [hm]; ring⟩
  · have hsplit : (2 : ℤ) ^ k = 2 ^ (k - f) * 2 ^ f := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit]
    ring

theorem ca_oa7 (n : ℕ) : (2123 : ℚ) / 2048 * 2 ^ (n + 11) = 2123 * 2 ^ n := by
  rw [pow_add]
  norm_num
  ring

theorem ca_oa8q0 (n : ℕ) : (6433 : ℚ) / 4096 * 2 ^ (n + 12) = 6433 * 2 ^ n := by
  rw [pow_add]
  norm_num
  ring

theorem ca_oa8q1 (n : ℕ) : (10679 : ℚ) / 8192 * 2 ^ (n + 13) = 10679 * 2 ^ n := by
  rw [pow_add]
  norm_num
  ring

theorem sameL_top_222 :
    (1 + 3 / 2 ^ 3 + 3 ^ 2 / 2 ^ 7 + 3 ^ 3 / 2 ^ 10 + 3 ^ 4 / 2 ^ 11 : ℚ)
      - 3 * (1 + 3 / 2 ^ 9 + 3 ^ 2 / 2 ^ 11 + 3 ^ 3 / 2 ^ 12)
      = -6305 / 4096 := by norm_num

theorem sameL_top_24 :
    (1 + 3 / 2 ^ 3 + 3 ^ 2 / 2 ^ 7 + 3 ^ 3 / 2 ^ 10 + 3 ^ 4 / 2 ^ 15 : ℚ)
      - 3 * (1 + 3 / 2 ^ 11 + 3 ^ 2 / 2 ^ 12 + 3 ^ 3 / 2 ^ 15)
      = -6305 / 4096 := by norm_num

end FPeelInterferenceStage2
