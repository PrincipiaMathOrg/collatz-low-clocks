import Mathlib

/- [lean-b] lean-84f721523815 stage17 abstract core (DRAFT, gated
   behind chain0800; do not submit manually).
   Excess difference nonneg/neg iff oa/ob comparison. Abstract-conditional only:
   Gamma NOT established; oa <= 5 => q = 2 FALSE without Even q. -/

namespace LemmaBpStage17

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


theorem excess_nonneg_iff (e0 oa ob : ℕ) (hob : 1 ≤ ob) :
    0 ≤ 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
      - ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa)
    ↔ oa ≤ ob := by
  rw [excess_diff e0 oa ob hob]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hpow : (3 : ℤ) ^ ob < 3 ^ oa := by
      exact_mod_cast pow_lt_pow_right₀ (by norm_num) hlt
    linarith
  · intro hle
    have hpow : (3 : ℤ) ^ oa ≤ 3 ^ ob := by
      exact_mod_cast pow_le_pow_right₀ (by norm_num) hle
    linarith

theorem excess_neg_iff (e0 oa ob : ℕ) (hob : 1 ≤ ob) :
    3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
      - ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa) < 0
    ↔ ob < oa := by
  rw [excess_diff e0 oa ob hob]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have hpow : (3 : ℤ) ^ oa ≤ 3 ^ ob := by
      exact_mod_cast pow_le_pow_right₀ (by norm_num) hle
    linarith
  · intro hlt
    have hpow : (3 : ℤ) ^ ob < 3 ^ oa := by
      exact_mod_cast pow_lt_pow_right₀ (by norm_num) hlt
    linarith

end LemmaBpStage17
