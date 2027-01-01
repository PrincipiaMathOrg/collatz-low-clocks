import Mathlib

/- [lean-b] lean-661d77adf1f0 stage13 abstract core (DRAFT, gated
   behind chain0400; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp:
   q >= 32 => oa >= 53 (factor 2147483649);
   q >= 33 => oa >= 55 (factor 4294967297);
   q >= 34 => oa >= 57 (factor 8589934593).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage13

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

theorem oa_ge_53_of_q_ge_32 (q oa : ℕ) (hq : 32 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    53 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 2147483649 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 31 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 2147483649 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_55_of_q_ge_33 (q oa : ℕ) (hq : 33 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    55 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 4294967297 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 32 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 4294967297 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_57_of_q_ge_34 (q oa : ℕ) (hq : 34 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    57 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 8589934593 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 33 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 8589934593 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage13
