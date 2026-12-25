import Mathlib

/- [lean-b] lean-661d77adf1f0 stage6 abstract core (DRAFT, gated
   behind chain2100; do not submit manually).
   Sharper pricing corollaries, same h4 as stage1/4/5, exact sharp:
   q >= 11 => oa >= 18 (factor 1025: 1025*2^17 > 3^17, 1025*2^18 < 3^18);
   q >= 12 => oa >= 19 (factor 2049: 2049*2^18 > 3^18, 2049*2^19 < 3^19);
   q >= 13 => oa >= 21 (factor 4097: 4097*2^20 > 3^20, 4097*2^21 < 3^21).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage6

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

theorem oa_ge_eighteen_of_q_ge_eleven (q oa : ℕ) (hq : 11 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    18 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 1025 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 10 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 1025 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_nineteen_of_q_ge_twelve (q oa : ℕ) (hq : 12 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    19 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 2049 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 11 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 2049 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_twentyone_of_q_ge_thirteen (q oa : ℕ) (hq : 13 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    21 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 4097 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 12 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 4097 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage6
