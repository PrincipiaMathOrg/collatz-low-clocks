import Mathlib

/- [lean-b] lean-661d77adf1f0 stage57 abstract core (DRAFT, gated;
   do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp: q>=164=>oa>=279, q>=165=>oa>=281, q>=166=>oa>=283.
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage57

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

set_option exponentiation.threshold 1024 in
theorem oa_ge_279_of_q_ge_164 (q oa : ℕ) (hq : 164 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    279 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 11692013098647223345629478661730264157247460343809 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 163 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 11692013098647223345629478661730264157247460343809 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

set_option exponentiation.threshold 1024 in
theorem oa_ge_281_of_q_ge_165 (q oa : ℕ) (hq : 165 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    281 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 23384026197294446691258957323460528314494920687617 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 164 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 23384026197294446691258957323460528314494920687617 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

set_option exponentiation.threshold 1024 in
theorem oa_ge_283_of_q_ge_166 (q oa : ℕ) (hq : 166 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    283 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 46768052394588893382517914646921056628989841375233 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 165 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 46768052394588893382517914646921056628989841375233 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage57
