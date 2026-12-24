import Mathlib

/- [lean-b] lean-661d77adf1f0 stage15 abstract core (DRAFT, gated
   behind chain0500; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp:
   q >= 38 => oa >= 64 (factor 137438953473);
   q >= 39 => oa >= 65 (factor 274877906945);
   q >= 40 => oa >= 67 (factor 549755813889).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage15

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_64_of_q_ge_38 (q oa : ℕ) (hq : 38 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    64 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 137438953473 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 37 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 137438953473 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_65_of_q_ge_39 (q oa : ℕ) (hq : 39 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    65 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 274877906945 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 38 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 274877906945 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_67_of_q_ge_40 (q oa : ℕ) (hq : 40 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    67 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 549755813889 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 39 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 549755813889 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage15
