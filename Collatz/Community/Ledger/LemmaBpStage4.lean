import Mathlib

/- [lean-b] lean-84f721523815 stage4 abstract core (DRAFT, gated
   behind chain2000; do not submit manually).
   Strict consumer corollaries of stage1/3 excess algebra,
   self-contained: Ca excess < Cb excess iff oa < ob;
   Cb excess = 0 iff ob = 1; Cb excess >= 0 for ob >= 1.
   Abstract-conditional only: Gamma NOT Lean-established;
   oa <= 5 => q = 2 is FALSE without Even q (stage2 witness). -/

namespace LemmaBpStage4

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

/-- Ca excess strictly below Cb excess iff oa < ob. -/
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

/-- Cb excess is nonnegative for ob ≥ 1. -/
theorem cb_excess_nonneg (e0 ob : ℕ) (hob : 1 ≤ ob) :
    0 ≤ 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, ob = m + 1 := ⟨ob - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hle : (2 : ℤ) ^ m ≤ 3 ^ m := by
    exact pow_le_pow_left₀ (show (0 : ℤ) ≤ 2 by norm_num) (show (2 : ℤ) ≤ 3 by norm_num) m
  have hpos : (0 : ℤ) ≤ 3 * 2 ^ e0 := by positivity
  exact mul_nonneg hpos (by linarith)

/-- Cb excess vanishes iff ob = 1. -/
theorem cb_excess_eq_zero_iff (e0 ob : ℕ) (hob : 1 ≤ ob) :
    3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ) = 0 ↔ ob = 1 := by
  constructor
  · intro hzero
    by_contra hne
    have hge : 2 ≤ ob := by omega
    obtain ⟨m, rfl⟩ : ∃ m, ob = m + 2 := ⟨ob - 2, by omega⟩
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub] at hzero
    have hlt : (2 : ℤ) ^ (m + 1) < 3 ^ (m + 1) := by
      exact pow_lt_pow_left₀ (show (2 : ℤ) < 3 by norm_num) (show (0 : ℤ) ≤ 2 by norm_num) (show m + 1 ≠ 0 by omega)
    have hpos : (0 : ℤ) < 3 * 2 ^ e0 := by positivity
    have : 0 < 3 * 2 ^ e0 * (3 ^ (m + 1) - 2 ^ (m + 1) : ℤ) :=
      mul_pos hpos (by linarith)
    linarith
  · intro h1
    rw [h1]
    norm_num

end LemmaBpStage4
