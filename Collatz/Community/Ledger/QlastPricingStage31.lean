import Mathlib

/- [lean-b] lean-661d77adf1f0 stage31 abstract core (DRAFT, gated
   behind chain1510; do not submit manually).
   Sharper pricing corollaries, same h4, exact sharp: q>=86=>oa>=146, q>=87=>oa>=148, q>=88=>oa>=149.
   Abstract-conditional only: Gamma NOT established;
   q_last = 2 globally is FALSE. -/

namespace QlastPricingStage31

theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4


theorem oa_ge_146_of_q_ge_86 (q oa : ℕ) (hq : 86 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    146 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 38685626227668133590597633 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 85 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 38685626227668133590597633 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_148_of_q_ge_87 (q oa : ℕ) (hq : 87 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    148 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 77371252455336267181195265 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 86 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 77371252455336267181195265 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

theorem oa_ge_149_of_q_ge_88 (q oa : ℕ) (hq : 88 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    149 ≤ oa := by
  by_contra h
  push Not at h
  have hfact : 154742504910672534362390529 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 87 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 154742504910672534362390529 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

end QlastPricingStage31
