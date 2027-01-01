import Mathlib

/- f-peel interference stage 4 (lean-03b8b20d0090), sources
n-953b5c1046 / n-fc61277325. Abstract core only: the oa8q0 and oa8q1
instantiations of odd-coefficient interference (6433 and 10679 are odd;
if f < L-13 resp. f < L-14 then 6433*2^(L-13)+odd*2^f resp.
10679*2^(L-14)+odd*2^f equals odd'*2^f with odd' odd, so the hit
exponent equals f), and sharpness of the strict inequality: at the
boundary f = k, c*2^f + odd*2^f with c, odd odd is even*2^f, so the
exponent conclusion fails in general without f < k.
NOT established: f-peel recursion, hit decomposition, constructions as
hits, census completeness, mu/Gamma. Abstract-conditional only. -/

namespace FPeelInterferenceStage4

theorem general_hit_exponent {c odd : ℤ} {k f : ℕ} (hc : Odd c)
    (hodd : Odd odd) (hf : f < k) :
    ∃ odd' : ℤ, Odd odd' ∧ c * 2 ^ k + odd * 2 ^ f = odd' * 2 ^ f := by
  refine ⟨c * 2 ^ (k - f) + odd, ?_, ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, k - f = j + 1 := ⟨k - f - 1, by omega⟩
    rw [hj, pow_succ]
    obtain ⟨m, hm⟩ := hodd
    exact ⟨c * 2 ^ j + m, by rw [hm]; ring⟩
  · have hsplit : (2 : ℤ) ^ k = 2 ^ (k - f) * 2 ^ f := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit]
    ring

theorem oa8q0_hit {L f : ℕ} {odd : ℤ} (hodd : Odd odd)
    (hf : f < L - 13) :
    ∃ odd' : ℤ, Odd odd' ∧
      6433 * 2 ^ (L - 13) + odd * 2 ^ f = odd' * 2 ^ f :=
  general_hit_exponent (by norm_num) hodd hf

theorem oa8q1_hit {L f : ℕ} {odd : ℤ} (hodd : Odd odd)
    (hf : f < L - 14) :
    ∃ odd' : ℤ, Odd odd' ∧
      10679 * 2 ^ (L - 14) + odd * 2 ^ f = odd' * 2 ^ f :=
  general_hit_exponent (by norm_num) hodd hf

theorem boundary_even {c odd : ℤ} {f : ℕ} (hc : Odd c)
    (hodd : Odd odd) :
    ∃ m : ℤ, c * 2 ^ f + odd * 2 ^ f = (2 * m) * 2 ^ f := by
  obtain ⟨a, ha⟩ := hc
  obtain ⟨b, hb⟩ := hodd
  exact ⟨a + b + 1, by rw [ha, hb]; ring⟩

end FPeelInterferenceStage4
