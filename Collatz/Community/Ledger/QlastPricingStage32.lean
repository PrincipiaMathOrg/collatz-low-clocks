import Mathlib

/- [lean-b] lean-661d77adf1f0 stage32 abstract core (DRAFT, gated
   behind chain1600; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp: q>=89=>oa>=151, q>=90=>oa>=153, q>=91=>oa>=154.
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage32

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_151_of_q_ge_89 (q oa : ℕ) (hq : 89 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    151 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 309485009821345068724781057 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 88 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 309485009821345068724781057 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_153_of_q_ge_90 (q oa : ℕ) (hq : 90 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    153 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 618970019642690137449562113 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 89 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 618970019642690137449562113 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_154_of_q_ge_91 (q oa : ℕ) (hq : 91 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    154 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 1237940039285380274899124225 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 90 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 1237940039285380274899124225 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage32
