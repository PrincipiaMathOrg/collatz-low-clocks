import Mathlib

/- [lean-b] lean-661d77adf1f0 stage24 abstract core (DRAFT, gated
   behind chain1110; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp:
   q >= 65 => oa >= 110; q >= 66 => oa >= 112; q >= 67 => oa >= 113.
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage24

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_110_of_q_ge_65 (q oa : ℕ) (hq : 65 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    110 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 18446744073709551617 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 64 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 18446744073709551617 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_112_of_q_ge_66 (q oa : ℕ) (hq : 66 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    112 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 36893488147419103233 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 65 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 36893488147419103233 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_113_of_q_ge_67 (q oa : ℕ) (hq : 67 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    113 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 73786976294838206465 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 66 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 73786976294838206465 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage24
