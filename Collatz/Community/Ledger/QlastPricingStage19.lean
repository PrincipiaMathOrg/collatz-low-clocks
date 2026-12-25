import Mathlib

/- [lean-b] lean-661d77adf1f0 stage19 abstract core (DRAFT, gated
   behind chain0800; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp:
   q >= 50 => oa >= 84 (factor 562949953421313);
   q >= 51 => oa >= 86 (factor 1125899906842625);
   q >= 52 => oa >= 88 (factor 2251799813685249).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage19

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_84_of_q_ge_50 (q oa : ℕ) (hq : 50 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    84 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 562949953421313 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 49 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 562949953421313 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_86_of_q_ge_51 (q oa : ℕ) (hq : 51 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    86 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 1125899906842625 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 50 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 1125899906842625 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_88_of_q_ge_52 (q oa : ℕ) (hq : 52 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    88 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 2251799813685249 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 51 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 2251799813685249 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage19
