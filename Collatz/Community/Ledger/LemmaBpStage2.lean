import Mathlib

/- [lean-b] lean-84f721523815 stage2 abstract core (DRAFT, gated
   behind chain1715/1820; do not submit manually).
   Pricing consumer form (3/2)^oa > 1 + 2^(q-1), i.e.
   2^(q-1)*2^oa + 2^oa < 3^oa: q ≥ 4 forces oa ≥ 6, and
   oa ≤ 5 with q even, q ≥ 2 forces q = 2.
   HYGIENE: oa ≤ 5 alone does NOT force q = 2 (q = 3, oa = 4:
   5*16 = 80 < 81); Even q is an explicit hypothesis.
   Overlaps lean-661d stage1 corollaries; self-contained here.
   Gamma NOT Lean-established. -/

namespace LemmaBpStage2

/-- Factor bound: c * 2^oa < 3^oa whenever c ≤ 2^(q-1) + 1. -/
theorem factor_lt (q oa c : ℕ) (hc : c ≤ 2 ^ (q - 1) + 1)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    c * 2 ^ oa < 3 ^ oa := by
  calc c * 2 ^ oa ≤ (2 ^ (q - 1) + 1) * 2 ^ oa :=
        Nat.mul_le_mul hc le_rfl
    _ = 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa := by ring
    _ < 3 ^ oa := h4

/-- q ≥ 4 forces oa ≥ 6 (factor at least 9). -/
theorem oa_ge_six_of_q_ge_four (q oa : ℕ) (hq : 4 ≤ q)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    6 ≤ oa := by
  by_contra h
  push_neg at h
  have hfact : 9 ≤ 2 ^ (q - 1) + 1 := by
    have hle : 2 ^ 3 ≤ 2 ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
    omega
  have hlt := factor_lt q oa 9 hfact h4
  interval_cases oa <;> norm_num at hlt

/-- oa ≤ 5 with q even and q ≥ 2 forces q = 2.
    (Even is essential: q = 3, oa = 4 satisfies pricing.) -/
theorem q_eq_two_of_oa_le_five (q oa : ℕ) (hq : 2 ≤ q)
    (hqeven : Even q) (hoa : oa ≤ 5)
    (h4 : 2 ^ (q - 1) * 2 ^ oa + 2 ^ oa < 3 ^ oa) :
    q = 2 := by
  by_contra hne
  obtain ⟨m, hm⟩ := hqeven
  have hq4 : 4 ≤ q := by omega
  have h6 := oa_ge_six_of_q_ge_four q oa hq4 h4
  omega

/-- Sharpness witness: pricing holds at q = 3, oa = 4, so the
    Even hypothesis above cannot be dropped. -/
theorem pricing_q3_oa4 :
    2 ^ (3 - 1) * 2 ^ 4 + 2 ^ 4 < 3 ^ 4 := by norm_num

end LemmaBpStage2
