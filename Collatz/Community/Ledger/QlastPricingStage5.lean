import Mathlib

/- [lean-b] lean-661d77adf1f0 stage5 abstract core (DRAFT, gated
   behind chain2020; do not submit manually).
   Sharper pricing corollaries, same h4 as stage1/4, exact sharp:
   q >= 7 => oa >= 11 (factor 65: 65*2^10 > 3^10, 65*2^11 < 3^11);
   q >= 9 => oa >= 14 (factor 257: 257*2^13 > 3^13, 257*2^14 < 3^14);
   q >= 10 => oa >= 16 (factor 513: 513*2^15 > 3^15, 513*2^16 < 3^16).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage5

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

theorem oa_ge_eleven_of_q_ge_seven (q oa : ℕ) (hq : 7 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    11 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 65 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 6 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 65 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_fourteen_of_q_ge_nine (q oa : ℕ) (hq : 9 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    14 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 257 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 8 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 257 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_sixteen_of_q_ge_ten (q oa : ℕ) (hq : 10 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    16 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 513 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 9 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 513 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage5
