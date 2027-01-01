import Mathlib

/- [lean-b] lean-661d77adf1f0 stage23 abstract core (DRAFT, gated
   behind chain1100; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp:
   q >= 62 => oa >= 105 (factor 2305843009213693953);
   q >= 63 => oa >= 106 (factor 4611686018427387905);
   q >= 64 => oa >= 108 (factor 9223372036854775809).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage23

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_105_of_q_ge_62 (q oa : ℕ) (hq : 62 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    105 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 2305843009213693953 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 61 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 2305843009213693953 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_106_of_q_ge_63 (q oa : ℕ) (hq : 63 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    106 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 4611686018427387905 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 62 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 4611686018427387905 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_108_of_q_ge_64 (q oa : ℕ) (hq : 64 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    108 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 9223372036854775809 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 63 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 9223372036854775809 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage23
