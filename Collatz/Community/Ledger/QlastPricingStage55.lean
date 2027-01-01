import Mathlib

/- [lean-b] lean-661d77adf1f0 stage55 abstract core (DRAFT, gated;
   do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp: q>=158=>oa>=269, q>=159=>oa>=271, q>=160=>oa>=272.
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage55

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

set_option exponentiation.threshold 1024 in
theorem oa_ge_269_of_q_ge_158 (q oa : ℕ) (hq : 158 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    269 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 182687704666362864775460604089535377456991567873 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 157 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 182687704666362864775460604089535377456991567873 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

set_option exponentiation.threshold 1024 in
theorem oa_ge_271_of_q_ge_159 (q oa : ℕ) (hq : 159 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    271 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 365375409332725729550921208179070754913983135745 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 158 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 365375409332725729550921208179070754913983135745 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

set_option exponentiation.threshold 1024 in
theorem oa_ge_272_of_q_ge_160 (q oa : ℕ) (hq : 160 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    272 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 730750818665451459101842416358141509827966271489 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 159 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 730750818665451459101842416358141509827966271489 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage55
