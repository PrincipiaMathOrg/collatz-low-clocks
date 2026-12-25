import Mathlib

/- [lean-b] lean-661d77adf1f0 stage58 abstract core (DRAFT, gated;
   do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp: q>=167=>oa>=284, q>=168=>oa>=286, q>=169=>oa>=288.
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage58

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

set_option exponentiation.threshold 1024 in
theorem oa_ge_284_of_q_ge_167 (q oa : ℕ) (hq : 167 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    284 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 93536104789177786765035829293842113257979682750465 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 166 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 93536104789177786765035829293842113257979682750465 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

set_option exponentiation.threshold 1024 in
theorem oa_ge_286_of_q_ge_168 (q oa : ℕ) (hq : 168 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    286 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 187072209578355573530071658587684226515959365500929 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 167 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 187072209578355573530071658587684226515959365500929 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

set_option exponentiation.threshold 1024 in
theorem oa_ge_288_of_q_ge_169 (q oa : ℕ) (hq : 169 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    288 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 374144419156711147060143317175368453031918731001857 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 168 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 374144419156711147060143317175368453031918731001857 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage58
