import Mathlib

/- [lean-b] lean-84f721523815 stage6 abstract core (DRAFT, gated
   behind chain2210; do not submit manually).
   Strict-order consumer corollaries, self-contained:
   Ca excess < Cb excess iff oa < ob; Ca excess strictly
   increases in oa; gap sign. Abstract-conditional only:
   Gamma NOT Lean-established; oa <= 5 => q = 2 is FALSE
   without Even q (stage2 witness). -/

namespace LemmaBpStage6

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

theorem ca_excess_lt_cb_iff (e0 oa ob : ℕ) (hob : 1 ≤ ob) :
    (2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa
      < 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
    ↔ oa < ob := by
  have hdiff := excess_diff e0 oa ob hob
  constructor
  · intro hlt
    by_contra hge
    push_neg at hge
    have hpow : (3 : ℤ) ^ ob ≤ 3 ^ oa := by
      exact_mod_cast pow_le_pow_right₀ (by norm_num) hge
    linarith
  · intro hlt
    have hpow : (3 : ℤ) ^ oa < 3 ^ ob := by
      exact_mod_cast pow_lt_pow_right₀ (by norm_num) hlt
    linarith

/-- Ca excess strictly increases when oa increments (ob fixed). -/
theorem ca_excess_lt_succ_oa (e0 oa ob : ℕ) :
    ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa : ℤ)
      < (2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1)
        + 3 ^ (oa + 1) := by
  have hpow : (3 : ℤ) ^ oa < 3 ^ (oa + 1) := by
    exact_mod_cast pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self oa)
  linarith

theorem gap_pos_of_lt (e0 oa ob : ℕ) (hob : 1 ≤ ob) (hlt : oa < ob) :
    0 < 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
      - ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa) := by
  rw [excess_diff e0 oa ob hob]
  have hpow : (3 : ℤ) ^ oa < 3 ^ ob := by
    exact_mod_cast pow_lt_pow_right₀ (by norm_num) hlt
  linarith

end LemmaBpStage6
