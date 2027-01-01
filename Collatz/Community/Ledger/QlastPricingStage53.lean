import Mathlib

/- [lean-b] lean-661d77adf1f0 stage53 abstract core (DRAFT, gated;
   do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp: q>=152=>oa>=259, q>=153=>oa>=260, q>=154=>oa>=262.
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage53

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

set_option exponentiation.threshold 1024 in
theorem oa_ge_259_of_q_ge_152 (q oa : ℕ) (hq : 152 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    259 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 2854495385411919762116571938898990272765493249 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 151 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 2854495385411919762116571938898990272765493249 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

set_option exponentiation.threshold 1024 in
theorem oa_ge_260_of_q_ge_153 (q oa : ℕ) (hq : 153 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    260 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 5708990770823839524233143877797980545530986497 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 152 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 5708990770823839524233143877797980545530986497 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

set_option exponentiation.threshold 1024 in
theorem oa_ge_262_of_q_ge_154 (q oa : ℕ) (hq : 154 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    262 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 11417981541647679048466287755595961091061972993 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 153 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 11417981541647679048466287755595961091061972993 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage53
