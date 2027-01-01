import Mathlib

/- [lean-b] lean-661d77adf1f0 stage11 abstract core (DRAFT, gated
   behind chain0100; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp:
   q >= 26 => oa >= 43 (factor 33554433: 33554433*2^42 > 3^42, 33554433*2^43 < 3^43);
   q >= 27 => oa >= 45 (factor 67108865: 67108865*2^44 > 3^44, 67108865*2^45 < 3^45);
   q >= 28 => oa >= 47 (factor 134217729: 134217729*2^46 > 3^46, 134217729*2^47 < 3^47).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage11

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4



theorem oa_ge_43_of_q_ge_26 (q oa : ℕ) (hq : 26 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    43 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 33554433 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 25 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 33554433 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_45_of_q_ge_27 (q oa : ℕ) (hq : 27 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    45 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 67108865 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 26 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 67108865 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_47_of_q_ge_28 (q oa : ℕ) (hq : 28 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    47 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 134217729 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 27 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 134217729 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage11
