import Mathlib

/- [lean-b] lean-84f721523815 stage7 abstract core (DRAFT, gated
   behind chain2300; do not submit manually).
   Gap sign/equality packaging, self-contained: gap = 0 iff
   oa = ob; gap < 0 iff ob < oa; Ca excess = Cb excess iff
   oa = ob. Abstract-conditional only: Gamma NOT
   Lean-established; oa <= 5 => q = 2 is FALSE without
   Even q (stage2 witness). -/

namespace LemmaBpStage7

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

theorem gap_eq_zero_iff (e0 oa ob : ℕ) (hob : 1 ≤ ob) :
    3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
      - ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa)
      = 0 ↔ oa = ob := by
  rw [excess_diff e0 oa ob hob]
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (3 : ℤ) ^ oa < 3 ^ ob := by
        exact_mod_cast pow_lt_pow_right₀ (by norm_num) hlt
      linarith
    · have hpow : (3 : ℤ) ^ ob < 3 ^ oa := by
        exact_mod_cast pow_lt_pow_right₀ (by norm_num) hgt
      linarith
  · intro h
    rw [h]
    ring

theorem gap_neg_iff (e0 oa ob : ℕ) (hob : 1 ≤ ob) :
    3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
      - ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa)
      < 0 ↔ ob < oa := by
  rw [excess_diff e0 oa ob hob]
  constructor
  · intro h
    by_contra hge
    push_neg at hge
    have hpow : (3 : ℤ) ^ oa ≤ 3 ^ ob := by
      exact_mod_cast pow_le_pow_right₀ (by norm_num) hge
    linarith
  · intro hlt
    have hpow : (3 : ℤ) ^ ob < 3 ^ oa := by
      exact_mod_cast pow_lt_pow_right₀ (by norm_num) hlt
    linarith

theorem ca_excess_eq_cb_iff (e0 oa ob : ℕ) (hob : 1 ≤ ob) :
    (2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa
      = 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
    ↔ oa = ob := by
  have h := gap_eq_zero_iff e0 oa ob hob
  constructor
  · intro heq
    apply h.mp
    linarith
  · intro heq
    have hz := h.mpr heq
    linarith

end LemmaBpStage7
