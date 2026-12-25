import Mathlib

/- f-peel interference stage 3 (lean-03b8b20d0090), sources
n-953b5c1046 / n-fc61277325. Abstract packaging only: the L+2 top
identity P' + 3*alpha7/4 - 3*P7_6/4 = alpha8q0 for gap type (2,2,2,...)
with P'(offsets 0,3,7,8,14,16,18), P7_6(offsets 0,9,11,12,14,16),
P(offsets) = sum_i 3^i/2^(offset_i); upper-bound packaging: if
interference at the top gives e0 = f0 (resp. e0 = f0^8 = f0+2) while
e0 = L-1, then L <= f0+12 (resp. L <= f0+15) -- the interference
hypothesis itself is explicit, not proved here; Odd (3*odd) (v2(3x)=v2(x)
core, C8=3*C7 peel step).
NOT established: f-peel recursion, that interference applies at top,
constructions as hits, census, mu/Gamma. Abstract-conditional only. -/

namespace FPeelInterferenceStage3

theorem L_add2_top_identity :
    (1 + 3 / 2 ^ 3 + 3 ^ 2 / 2 ^ 7 + 3 ^ 3 / 2 ^ 8 + 3 ^ 4 / 2 ^ 14
        + 3 ^ 5 / 2 ^ 16 + 3 ^ 6 / 2 ^ 18 : ℚ)
      + 3 * (2123 / 2048) / 4
      - 3 * (1 + 3 / 2 ^ 9 + 3 ^ 2 / 2 ^ 11 + 3 ^ 3 / 2 ^ 12
          + 3 ^ 4 / 2 ^ 14 + 3 ^ 5 / 2 ^ 16) / 4
      = 6433 / 4096 := by norm_num

theorem L_le_f0_add_12_of_top {L f0 e0 : ℕ} (he0 : e0 = L - 1)
    (hinter : e0 = f0) (hL : 1 ≤ L) : L ≤ f0 + 12 := by omega

theorem L_le_f0_add_15_of_top {L f0 f08 e0 : ℕ} (he0 : e0 = L - 1)
    (hinter : e0 = f08) (h8 : f08 = f0 + 2) (hL : 1 ≤ L) :
    L ≤ f0 + 15 := by omega

theorem odd_three_mul {x : ℤ} (hx : Odd x) : Odd (3 * x) := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨3 * k + 1, by rw [hk]; ring⟩

end FPeelInterferenceStage3
