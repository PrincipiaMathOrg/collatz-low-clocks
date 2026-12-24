import Mathlib

/- [lean-b] lean-661d77adf1f0 stage21 abstract core (DRAFT, gated
   behind chain0900; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp:
   q >= 56 => oa >= 95 (factor 36028797018963969);
   q >= 57 => oa >= 96 (factor 72057594037927937);
   q >= 58 => oa >= 98 (factor 144115188075855873).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage21

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_95_of_q_ge_56 (q oa : ℕ) (hq : 56 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    95 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 36028797018963969 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 55 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 36028797018963969 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_96_of_q_ge_57 (q oa : ℕ) (hq : 57 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    96 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 72057594037927937 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 56 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 72057594037927937 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_98_of_q_ge_58 (q oa : ℕ) (hq : 58 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    98 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 144115188075855873 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 57 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 144115188075855873 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage21
