import Mathlib

/- [lean-b] lean-661d77adf1f0 stage7 abstract core (DRAFT, gated
   behind chain2200; do not submit manually).
   Sharper pricing corollaries, same h4 as stage1/4/5/6, exact sharp:
   q >= 14 => oa >= 23 (factor 8193: 8193*2^22 > 3^22, 8193*2^23 < 3^23);
   q >= 15 => oa >= 24 (factor 16385: 16385*2^23 > 3^23, 16385*2^24 < 3^24);
   q >= 16 => oa >= 26 (factor 32769: 32769*2^25 > 3^25, 32769*2^26 < 3^26).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage7

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

theorem oa_ge_twentythree_of_q_ge_fourteen (q oa : ℕ) (hq : 14 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    23 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 8193 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 13 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 8193 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_twentyfour_of_q_ge_fifteen (q oa : ℕ) (hq : 15 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    24 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 16385 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 14 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 16385 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_twentysix_of_q_ge_sixteen (q oa : ℕ) (hq : 16 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    26 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 32769 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 15 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 32769 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage7
