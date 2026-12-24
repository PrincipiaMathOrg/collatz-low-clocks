import Mathlib

/- [lean-b] lean-661d77adf1f0 stage17 abstract core (DRAFT, gated
   behind chain0700; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp:
   q >= 44 => oa >= 74 (factor 8796093022209);
   q >= 45 => oa >= 76 (factor 17592186044417);
   q >= 46 => oa >= 77 (factor 35184372088833).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage17

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_74_of_q_ge_44 (q oa : ℕ) (hq : 44 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    74 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 8796093022209 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 43 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 8796093022209 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_76_of_q_ge_45 (q oa : ℕ) (hq : 45 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    76 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 17592186044417 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 44 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 17592186044417 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_77_of_q_ge_46 (q oa : ℕ) (hq : 46 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    77 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 35184372088833 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 45 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 35184372088833 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage17
