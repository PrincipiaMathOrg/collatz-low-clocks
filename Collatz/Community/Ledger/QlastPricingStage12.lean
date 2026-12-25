import Mathlib

/- [lean-b] lean-661d77adf1f0 stage12 abstract core (DRAFT, gated
   behind chain0300; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp:
   q >= 29 => oa >= 48 (factor 268435457);
   q >= 30 => oa >= 50 (factor 536870913);
   q >= 31 => oa >= 52 (factor 1073741825).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage12

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

theorem oa_ge_48_of_q_ge_29 (q oa : ℕ) (hq : 29 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    48 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 268435457 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 28 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 268435457 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_50_of_q_ge_30 (q oa : ℕ) (hq : 30 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    50 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 536870913 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 29 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 536870913 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_52_of_q_ge_31 (q oa : ℕ) (hq : 31 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    52 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 1073741825 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 30 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 1073741825 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage12
