import Mathlib

/- [lean-b] lean-661d77adf1f0 stage4 abstract core (DRAFT, do not
   submit until chain1810 finishes).
   Sharper pricing corollaries (n-9153e5f6f4): q ≥ 6 => oa ≥ 9
   (factor 33, sharp: 33·2^8 > 3^8, 33·2^9 < 3^9);
   q ≥ 8 => oa ≥ 12 (factor 129, sharp: 129·2^11 > 3^11,
   129·2^12 < 3^12). Hypothesis h4 as in stage1.
   Abstract-conditional only: Gamma NOT established. -/

namespace QlastPricingStage4

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

theorem oa_ge_nine_of_q_ge_six (q oa : ℕ) (hq : 6 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    9 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 33 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 5 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 33 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_twelve_of_q_ge_eight (q oa : ℕ) (hq : 8 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    12 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 129 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 7 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 129 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage4
