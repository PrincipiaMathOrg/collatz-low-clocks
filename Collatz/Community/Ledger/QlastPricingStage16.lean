import Mathlib

/- [lean-b] lean-661d77adf1f0 stage16 abstract core (DRAFT, gated
   behind chain0500; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp:
   q >= 41 => oa >= 69 (factor 1099511627777);
   q >= 42 => oa >= 71 (factor 2199023255553);
   q >= 43 => oa >= 72 (factor 4398046511105).
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage16

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_69_of_q_ge_41 (q oa : ℕ) (hq : 41 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    69 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 1099511627777 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 40 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 1099511627777 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_71_of_q_ge_42 (q oa : ℕ) (hq : 42 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    71 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 2199023255553 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 41 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 2199023255553 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_72_of_q_ge_43 (q oa : ℕ) (hq : 43 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    72 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 4398046511105 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 42 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 4398046511105 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage16
