import Mathlib

/- [lean-b] lean-84f721523815 stage3 abstract core (DRAFT, gated
   behind chain1905; do not submit manually).
   Consumer corollaries of stage1 excess algebra, self-contained:
   Cb excess ≥ Ca excess iff ob ≥ oa; Cb excess > 0 iff ob ≥ 2;
   B' bound is strict over 2^(L-1) when ob ≥ 2.
   Gamma NOT Lean-established. -/

namespace LemmaBpStage3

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

/-- Cb excess ≥ Ca excess iff ob ≥ oa. -/
theorem cb_excess_ge_ca_iff (e0 oa ob : ℕ) (hob : 1 ≤ ob) :
    (2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa
      ≤ 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
    ↔ oa ≤ ob := by
  have hdiff := excess_diff e0 oa ob hob
  constructor
  · intro hle
    by_contra hlt
    push_neg at hlt
    have hpow : (3 : ℤ) ^ ob < 3 ^ oa := by
      exact_mod_cast pow_lt_pow_right₀ (by norm_num) hlt
    linarith
  · intro hle
    have hpow : (3 : ℤ) ^ oa ≤ 3 ^ ob := by
      exact_mod_cast pow_le_pow_right₀ (by norm_num) hle
    linarith

/-- Cb excess is strictly positive when ob ≥ 2. -/
theorem cb_excess_pos (e0 ob : ℕ) (hob : 2 ≤ ob) :
    0 < 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, ob = m + 2 := ⟨ob - 2, by omega⟩
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  have hlt : (2 : ℤ) ^ (m + 1) < 3 ^ (m + 1) := by
    exact pow_lt_pow_left₀ (show (2 : ℤ) < 3 by norm_num) (show (0 : ℤ) ≤ 2 by norm_num) (show m + 1 ≠ 0 by omega)
  have hpos : (0 : ℤ) < 3 * 2 ^ e0 := by positivity
  exact mul_pos hpos (by linarith)

/-- B' bound strict over 2^(L-1) when ob ≥ 2, from the caller
    decomposition hypothesis. -/
theorem cb_bound_strict (Cb rest : ℤ) (L e0 ob : ℕ) (hob : 2 ≤ ob)
    (hCb : Cb = 2 ^ (L - 1)
      + 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1)) + rest)
    (hrest : 0 ≤ rest) :
    2 ^ (L - 1) < Cb := by
  have hpos := cb_excess_pos e0 ob hob
  linarith

end LemmaBpStage3
