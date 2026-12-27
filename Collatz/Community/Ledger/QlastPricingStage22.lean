import Mathlib

/- [lean-b] lean-661d77adf1f0 stage22 abstract core (DRAFT, gated
   behind chain1000; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp:
   q >= 59 => oa >= 100 (factor 288230376151711745);
   q >= 60 => oa >= 101 (factor 576460752303423489);
   q >= 61 => oa >= 103 (factor 1152921504606846977).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage22

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_100_of_q_ge_59 (q oa : ℕ) (hq : 59 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    100 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 288230376151711745 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 58 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 288230376151711745 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_101_of_q_ge_60 (q oa : ℕ) (hq : 60 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    101 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 576460752303423489 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 59 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 576460752303423489 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_103_of_q_ge_61 (q oa : ℕ) (hq : 61 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    103 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 1152921504606846977 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 60 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 1152921504606846977 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage22
