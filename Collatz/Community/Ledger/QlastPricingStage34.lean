import Mathlib

/- [lean-b] lean-661d77adf1f0 stage34 abstract core (DRAFT, gated;
   do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp: q>=95=>oa>=161, q>=96=>oa>=163, q>=97=>oa>=165.
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage34

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

theorem oa_ge_161_of_q_ge_95 (q oa : ℕ) (hq : 95 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    161 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 19807040628566084398385987585 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 94 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 19807040628566084398385987585 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_163_of_q_ge_96 (q oa : ℕ) (hq : 96 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    163 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 39614081257132168796771975169 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 95 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 39614081257132168796771975169 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_165_of_q_ge_97 (q oa : ℕ) (hq : 97 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    165 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 79228162514264337593543950337 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 96 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 79228162514264337593543950337 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage34
