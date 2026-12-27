import Mathlib

/- [lean-b] lean-661d77adf1f0 stage27 abstract core (DRAFT, gated
   behind chain1310; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp: q>=74=>oa>=125, q>=75=>oa>=127, q>=76=>oa>=129.
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage27

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4




theorem oa_ge_125_of_q_ge_74 (q oa : ℕ) (hq : 74 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    125 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 9444732965739290427393 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 73 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 9444732965739290427393 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_127_of_q_ge_75 (q oa : ℕ) (hq : 75 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    127 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 18889465931478580854785 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 74 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 18889465931478580854785 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_129_of_q_ge_76 (q oa : ℕ) (hq : 76 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    129 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 37778931862957161709569 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 75 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 37778931862957161709569 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage27
