import Mathlib

/- [lean-b] lean-84f721523815 stage11 abstract core (DRAFT, gated
   behind chain0300; do not submit manually).
   Gap sign corollaries of excess_diff. Abstract-conditional only:
   Gamma NOT established; oa <= 5 => q = 2 FALSE without Even q. -/

namespace LemmaBpStage11

theorem excess_diff (e0 oa ob : ℕ) (hob : 1 ≤ ob) :
    3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
      - ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa)
      = 3 ^ ob - 3 ^ oa := by
  obtain ⟨m, rfl⟩ : ∃ m, ob = m + 1 := ⟨ob - 1, by omega⟩
  have hsplit : e0 + (m + 1) - 1 = e0 + m := by omega
  rw [hsplit]
  simp only [Nat.add_sub_cancel]
  have h2 : (2 : ℤ) ^ (e0 + m) = 2 ^ e0 * 2 ^ m := by rw [pow_add]
  have h3 : (3 : ℤ) ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
  rw [h2, h3]
  ring

theorem excess_pos_of_lt (e0 oa ob : ℕ) (hob : 1 ≤ ob) (h : oa < ob) :
    0 < 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
      - ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa) := by
  rw [excess_diff e0 oa ob hob]
  have hpow : (3 : ℤ) ^ oa < 3 ^ ob :=
    pow_lt_pow_right₀ (by norm_num) h
  linarith

theorem excess_eq_zero_of_eq (e0 oa : ℕ) (hoa : 1 ≤ oa) :
    3 * 2 ^ e0 * (3 ^ (oa - 1) - 2 ^ (oa - 1) : ℤ)
      - ((2 ^ e0 - 1) * 3 ^ oa - 3 * 2 ^ (e0 + oa - 1) + 3 ^ oa) = 0 := by
  rw [excess_diff e0 oa oa hoa]
  ring

end LemmaBpStage11
