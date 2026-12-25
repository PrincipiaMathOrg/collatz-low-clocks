import Mathlib

/- [lean-b] lean-661d77adf1f0 stage56 abstract core (DRAFT, gated;
   do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp: q>=161=>oa>=274, q>=162=>oa>=276, q>=163=>oa>=277.
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage56

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

set_option exponentiation.threshold 1024 in
theorem oa_ge_274_of_q_ge_161 (q oa : ℕ) (hq : 161 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    274 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 1461501637330902918203684832716283019655932542977 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 160 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 1461501637330902918203684832716283019655932542977 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

set_option exponentiation.threshold 1024 in
theorem oa_ge_276_of_q_ge_162 (q oa : ℕ) (hq : 162 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    276 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 2923003274661805836407369665432566039311865085953 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 161 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 2923003274661805836407369665432566039311865085953 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

set_option exponentiation.threshold 1024 in
theorem oa_ge_277_of_q_ge_163 (q oa : ℕ) (hq : 163 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    277 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 5846006549323611672814739330865132078623730171905 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 162 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 5846006549323611672814739330865132078623730171905 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage56
