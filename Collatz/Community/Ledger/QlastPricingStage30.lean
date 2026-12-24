import Mathlib

/- [lean-b] lean-661d77adf1f0 stage30 abstract core (DRAFT, gated
   behind chain1500; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp: q>=83=>oa>=141, q>=84=>oa>=142, q>=85=>oa>=144.
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage30

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_141_of_q_ge_83 (q oa : ℕ) (hq : 83 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    141 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 4835703278458516698824705 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 82 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 4835703278458516698824705 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_142_of_q_ge_84 (q oa : ℕ) (hq : 84 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    142 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 9671406556917033397649409 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 83 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 9671406556917033397649409 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_144_of_q_ge_85 (q oa : ℕ) (hq : 85 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    144 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 19342813113834066795298817 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 84 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 19342813113834066795298817 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage30
