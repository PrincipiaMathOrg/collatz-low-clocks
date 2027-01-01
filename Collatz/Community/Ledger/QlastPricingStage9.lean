import Mathlib

/- [lean-b] lean-661d77adf1f0 stage9 abstract core (DRAFT, gated
   behind chain2300; do not submit manually).
   Sharper pricing corollaries, same h4 as stage1/4/5/6/7, exact sharp:
   q >= 20 => oa >= 33 (factor 524289: 524289*2^32 > 3^32, 524289*2^33 < 3^33);
   q >= 21 => oa >= 35 (factor 1048577: 1048577*2^34 > 3^34, 1048577*2^35 < 3^35);
   q >= 22 => oa >= 36 (factor 2097153: 2097153*2^35 > 3^35, 2097153*2^36 < 3^36).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage9

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_thirtythree_of_q_ge_twenty (q oa : ℕ) (hq : 20 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    33 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 524289 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 19 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 524289 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_thirtyfive_of_q_ge_twentyone (q oa : ℕ) (hq : 21 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    35 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 1048577 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 20 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 1048577 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_thirtysix_of_q_ge_twentytwo (q oa : ℕ) (hq : 22 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    36 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 2097153 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 21 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 2097153 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage9
