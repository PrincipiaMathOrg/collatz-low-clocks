import Mathlib

/- [lean-b] lean-661d77adf1f0 stage54 abstract core (DRAFT, gated;
   do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp: q>=155=>oa>=264, q>=156=>oa>=265, q>=157=>oa>=267.
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage54

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

set_option exponentiation.threshold 1024 in
theorem oa_ge_264_of_q_ge_155 (q oa : ℕ) (hq : 155 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    264 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 22835963083295358096932575511191922182123945985 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 154 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 22835963083295358096932575511191922182123945985 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

set_option exponentiation.threshold 1024 in
theorem oa_ge_265_of_q_ge_156 (q oa : ℕ) (hq : 156 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    265 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 45671926166590716193865151022383844364247891969 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 155 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 45671926166590716193865151022383844364247891969 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

set_option exponentiation.threshold 1024 in
theorem oa_ge_267_of_q_ge_157 (q oa : ℕ) (hq : 157 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    267 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 91343852333181432387730302044767688728495783937 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 156 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 91343852333181432387730302044767688728495783937 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage54
