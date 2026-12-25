import Mathlib

/- [lean-b] lean-84f721523815 stage5 abstract core (DRAFT, gated
   behind chain2110; do not submit manually).
   Equality/order consumer corollaries, self-contained:
   Ca excess = Cb excess iff oa = ob; Ca <= Cb iff oa <= ob;
   Cb excess strictly increases in ob.
   Abstract-conditional only: Gamma NOT Lean-established;
   oa <= 5 => q = 2 is FALSE without Even q (stage2 witness). -/

namespace LemmaBpStage5

/-- Excess difference (stage1 identity, restated self-contained). -/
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

/-- Ca excess equals Cb excess iff oa = ob. -/
theorem ca_excess_eq_cb_iff (e0 oa ob : ℕ) (hob : 1 ≤ ob) :
    (2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa
      = 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
    ↔ oa = ob := by
  have hdiff := excess_diff e0 oa ob hob
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (3 : ℤ) ^ oa < 3 ^ ob := by
        exact_mod_cast pow_lt_pow_right₀ (by norm_num) hlt
      linarith
    · have hpow : (3 : ℤ) ^ ob < 3 ^ oa := by
        exact_mod_cast pow_lt_pow_right₀ (by norm_num) hgt
      linarith
  · intro heq
    rw [heq] at hdiff ⊢
    linarith

/-- Ca excess at most Cb excess iff oa <= ob. -/
theorem ca_excess_le_cb_iff (e0 oa ob : ℕ) (hob : 1 ≤ ob) :
    (2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa
      ≤ 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
    ↔ oa ≤ ob := by
  have hdiff := excess_diff e0 oa ob hob
  constructor
  · intro hle
    by_contra hgt
    push_neg at hgt
    have hpow : (3 : ℤ) ^ ob < 3 ^ oa := by
      exact_mod_cast pow_lt_pow_right₀ (by norm_num) hgt
    linarith
  · intro hle
    have hpow : (3 : ℤ) ^ oa ≤ 3 ^ ob := by
      exact_mod_cast pow_le_pow_right₀ (by norm_num) hle
    linarith

/-- Cb excess strictly increases with ob (for ob >= 1). -/
theorem cb_excess_lt_succ (e0 ob : ℕ) (hob : 1 ≤ ob) :
    3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
      < 3 * 2 ^ e0 * (3 ^ ob - 2 ^ ob : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, ob = m + 1 := ⟨ob - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ (3 : ℤ) m, pow_succ (2 : ℤ) m]
  have hle : (2 : ℤ) ^ m ≤ 3 ^ m := by
    exact pow_le_pow_left₀ (show (0 : ℤ) ≤ 2 by norm_num) (show (2 : ℤ) ≤ 3 by norm_num) m
  have h3pos : (0 : ℤ) < 3 ^ m := by positivity
  have hP : (0 : ℤ) < 3 * 2 ^ e0 := by positivity
  nlinarith [mul_pos hP (show (0 : ℤ) < 2 * 3 ^ m - 2 ^ m by linarith)]

end LemmaBpStage5
