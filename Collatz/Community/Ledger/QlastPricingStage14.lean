import Mathlib

/- [lean-b] lean-661d77adf1f0 stage14 abstract core (DRAFT, gated
   behind chain0500; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp:
   q >= 35 => oa >= 59 (factor 17179869185);
   q >= 36 => oa >= 60 (factor 34359738369);
   q >= 37 => oa >= 62 (factor 68719476737).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage14

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_59_of_q_ge_35 (q oa : ℕ) (hq : 35 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    59 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 17179869185 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 34 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 17179869185 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_60_of_q_ge_36 (q oa : ℕ) (hq : 36 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    60 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 34359738369 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 35 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 34359738369 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_62_of_q_ge_37 (q oa : ℕ) (hq : 37 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    62 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 68719476737 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 36 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 68719476737 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage14
