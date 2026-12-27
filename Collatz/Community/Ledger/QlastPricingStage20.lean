import Mathlib

/- [lean-b] lean-661d77adf1f0 stage20 abstract core (DRAFT, gated
   behind chain0900; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp:
   q >= 53 => oa >= 89 (factor 4503599627370497);
   q >= 54 => oa >= 91 (factor 9007199254740993);
   q >= 55 => oa >= 93 (factor 18014398509481985).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage20

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_89_of_q_ge_53 (q oa : ℕ) (hq : 53 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    89 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 4503599627370497 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 52 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 4503599627370497 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_91_of_q_ge_54 (q oa : ℕ) (hq : 54 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    91 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 9007199254740993 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 53 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 9007199254740993 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_93_of_q_ge_55 (q oa : ℕ) (hq : 55 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    93 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 18014398509481985 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 54 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 18014398509481985 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage20
