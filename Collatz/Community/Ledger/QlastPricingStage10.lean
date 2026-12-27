import Mathlib

/- [lean-b] lean-661d77adf1f0 stage10 abstract core (DRAFT, gated
   behind chain0100; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp:
   q >= 23 => oa >= 38 (factor 4194305: 4194305*2^37 > 3^37, 4194305*2^38 < 3^38);
   q >= 24 => oa >= 40 (factor 8388609: 8388609*2^39 > 3^39, 8388609*2^40 < 3^40);
   q >= 25 => oa >= 42 (factor 16777217: 16777217*2^41 > 3^41, 16777217*2^42 < 3^42).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage10

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_38_of_q_ge_23 (q oa : ℕ) (hq : 23 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    38 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 4194305 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 22 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 4194305 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_40_of_q_ge_24 (q oa : ℕ) (hq : 24 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    40 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 8388609 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 23 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 8388609 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_42_of_q_ge_25 (q oa : ℕ) (hq : 25 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    42 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 16777217 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 24 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 16777217 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage10
