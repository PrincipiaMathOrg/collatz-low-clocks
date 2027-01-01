import Mathlib

/- f-peel interference stage 1 (lean-03b8b20d0090), sources
n-953b5c1046 / n-fc61277325. Abstract core only: if the f-peel
remainder at some level is 2^f * odd with f < L - 12, then adding
Ca = 2123 * 2^(L-12) (oa7) gives 2^f * odd, i.e. the hit exponent
at that level equals f (v2 unchanged). Packaging: if e0 = L - 1
and e0 = f0 then L <= f0 + 12. Also C8 = 3 * C7 and the q0 top
identity alpha8q0 - 3 * alpha7 = -6305 / 4096.
Land2: proof-only restructure via the general odd-coefficient
lemma (as landed in stage 4); statements identical to land1.
NOT established: the f-peel recursion itself, that hit remainders
decompose as Ca + rem_i(f), constructions, census completeness,
mu/Gamma. Abstract-conditional only. -/

namespace FPeelInterferenceStage1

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

theorem hit_exponent_eq_f {L f : ℕ} {odd : ℤ} (hodd : Odd odd)
    (hf : f < L - 12) :
    ∃ odd' : ℤ, Odd odd' ∧
      2123 * 2 ^ (L - 12) + odd * 2 ^ f = odd' * 2 ^ f :=
  general_hit_exponent (by norm_num) hodd hf

theorem L_le_f0_add_12 {L f0 e0 : ℕ} (he0 : e0 = L - 1)
    (h : e0 = f0) (hL : 1 ≤ L) : L ≤ f0 + 12 := by omega

theorem C8_eq_three_C7 (d : ℕ) :
    (3 : ℤ) ^ 8 * (3 ^ d - 1) = 3 * (3 ^ 7 * (3 ^ d - 1)) := by ring

theorem q0_top_identity :
    (6433 : ℚ) / 4096 - 3 * (2123 / 2048) = -6305 / 4096 := by norm_num

end FPeelInterferenceStage1
