import Mathlib

/- [lean-b] lean-661d77adf1f0 stage52 abstract core (DRAFT, gated;
   do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp: q>=149=>oa>=254, q>=150=>oa>=255, q>=151=>oa>=257.
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage52

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

theorem oa_ge_254_of_q_ge_149 (q oa : ℕ) (hq : 149 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    254 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 356811923176489970264571492362373784095686657 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 148 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 356811923176489970264571492362373784095686657 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_255_of_q_ge_150 (q oa : ℕ) (hq : 150 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    255 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 713623846352979940529142984724747568191373313 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 149 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 713623846352979940529142984724747568191373313 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_257_of_q_ge_151 (q oa : ℕ) (hq : 151 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    257 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 1427247692705959881058285969449495136382746625 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 150 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 1427247692705959881058285969449495136382746625 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage52
