import Mathlib

/- [lean-b] lean-661d77adf1f0 stage1 abstract core (DRAFT, do not
   submit until chain1705/1715 finish).
   Integer corollaries of pricing inequality (4), taken as explicit
   hypothesis h4: 2^(q-1) * 2^oa + 2^oa < 3^oa, i.e.
   (3/2)^oa > 1 + 2^(q-1). Then oa >= 3 (q >= 2);
   q >= 4 => oa >= 6; oa <= 5 with q even, q >= 2 => q = 2.
   C(w) bounds (1)(2)(3) and derivation of (4) are later stages:
   q_last pricing / Gamma NOT established. q_last = 2 globally is
   FALSE (q = 4 example) and is NOT formalized here. -/

namespace QlastPricingStage1

/-- Goal form (4) with Nat subtraction equals the additive form. -/
theorem h4_equiv (q oa : ℕ) :
    (2 ^ (q - 1) * 2 ^ oa < 3 ^ oa - 2 ^ oa)
      ↔ 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa := by
  have hle : 2 ^ oa ≤ 3 ^ oa :=
    Nat.pow_le_pow_left (by norm_num) oa
  omega

/-- Factor bound: c * 2^oa < 3^oa whenever 2^(q-1) + 1 ≥ c. -/
theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

/-- oa ≥ 3 from (4) and q ≥ 2 (factor at least 3). -/
theorem oa_ge_three (q oa : ℕ) (hq : 2 ≤ q) (hoa : 1 ≤ oa)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    3 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 3 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 1 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 3 hfact h4
  interval_cases oa <;> norm_num at hlt

/-- q ≥ 4 forces oa ≥ 6 from (4) (factor at least 9). -/
theorem oa_ge_six_of_q_ge_four (q oa : ℕ) (hq : 4 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    6 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 9 ≤ 2 ^ (q - 1) + 1 := by
    have : 2 ^ 3 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 9 hfact h4
  have hoa0 : 0 ≤ oa := Nat.zero_le oa
  interval_cases oa <;> norm_num at hlt

/-- oa ≤ 5 with q even and q ≥ 2 forces q = 2. -/
theorem q_eq_two_of_oa_le_five (q oa : ℕ) (hq : 2 ≤ q)
    (hqeven : Even q) (hoa : oa ≤ 5)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    q = 2 := by
  by_contra hne
  obtain ⟨m, hm⟩ := hqeven
  have hq4 : 4 ≤ q := by omega
  have := oa_ge_six_of_q_ge_four q oa hq4 h4
  omega

end QlastPricingStage1
