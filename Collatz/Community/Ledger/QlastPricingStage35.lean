import Mathlib

/- [lean-b] lean-661d77adf1f0 stage35 abstract core (DRAFT, gated;
   do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp: q>=98=>oa>=166, q>=99=>oa>=168, q>=100=>oa>=170.
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage35

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

theorem oa_ge_166_of_q_ge_98 (q oa : ℕ) (hq : 98 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    166 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 158456325028528675187087900673 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 97 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 158456325028528675187087900673 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_168_of_q_ge_99 (q oa : ℕ) (hq : 99 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    168 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 316912650057057350374175801345 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 98 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 316912650057057350374175801345 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_170_of_q_ge_100 (q oa : ℕ) (hq : 100 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    170 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 633825300114114700748351602689 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 99 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 633825300114114700748351602689 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage35
