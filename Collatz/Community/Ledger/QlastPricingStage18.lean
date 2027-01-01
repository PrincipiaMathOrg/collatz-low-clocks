import Mathlib

/- [lean-b] lean-661d77adf1f0 stage18 abstract core (DRAFT, gated
   behind chain0800; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp:
   q >= 47 => oa >= 79 (factor 70368744177665);
   q >= 48 => oa >= 81 (factor 140737488355329);
   q >= 49 => oa >= 83 (factor 281474976710657).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage18

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_79_of_q_ge_47 (q oa : ℕ) (hq : 47 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    79 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 70368744177665 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 46 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 70368744177665 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_81_of_q_ge_48 (q oa : ℕ) (hq : 48 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    81 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 140737488355329 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 47 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 140737488355329 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_83_of_q_ge_49 (q oa : ℕ) (hq : 49 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    83 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 281474976710657 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 48 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 281474976710657 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage18
