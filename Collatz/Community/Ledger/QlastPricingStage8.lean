import Mathlib

/- [lean-b] lean-661d77adf1f0 stage8 abstract core (DRAFT, gated
   behind chain2300; do not submit manually).
   Sharper pricing corollaries, same h4 as stage1/4/5/6/7, exact sharp:
   q >= 17 => oa >= 28 (factor 65537: 65537*2^27 > 3^27, 65537*2^28 < 3^28);
   q >= 18 => oa >= 30 (factor 131073: 131073*2^29 > 3^29, 131073*2^30 < 3^30);
   q >= 19 => oa >= 31 (factor 262145: 262145*2^30 > 3^30, 262145*2^31 < 3^31).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage8

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

theorem oa_ge_twentyeight_of_q_ge_seventeen (q oa : ℕ) (hq : 17 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    28 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 65537 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 16 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 65537 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_thirty_of_q_ge_eighteen (q oa : ℕ) (hq : 18 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    30 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 131073 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 17 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 131073 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_thirtyone_of_q_ge_nineteen (q oa : ℕ) (hq : 19 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    31 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 262145 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 18 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 262145 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage8
