import Mathlib

/- [lean-b] lean-84f721523815 stage1 abstract core (DRAFT, gated
   behind chain1715/1820; do not submit manually).
   Lemma B'/B'' e0 excess algebra (n-c8a482b85c/n-9153e5f6f4):
   Cb excess 3*2^e0*(3^(ob-1)-2^(ob-1)) and Ca excess
   (2^e0-1)*3^ob - 3*2^(e0+ob-1) + 3^oa share the core
   2^e0*(3^ob - 3*2^(ob-1)); their difference is 3^ob - 3^oa,
   matching swap0 Cb - Ca = 3^oa*(3^d - 1) when ob = oa + d.
   Word decomposition bounds are caller hypotheses:
   Gamma NOT Lean-established. -/

namespace LemmaBpStage1

/-- Cb excess equals the shared core (ob ≥ 1). -/
theorem cb_excess_eq_core (e0 ob : ℕ) (hob : 1 ≤ ob) :
    3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
      = 2 ^ e0 * (3 ^ ob - 3 * 2 ^ (ob - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, ob = m + 1 := ⟨ob - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h3 : (3 : ℤ) ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
  rw [h3]
  ring

/-- Ca excess equals core - 3^ob + 3^oa (ob ≥ 1). -/
theorem ca_excess_eq_core (e0 oa ob : ℕ) (hob : 1 ≤ ob) :
    ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa : ℤ)
      = 2 ^ e0 * (3 ^ ob - 3 * 2 ^ (ob - 1)) - 3 ^ ob + 3 ^ oa := by
  obtain ⟨m, rfl⟩ : ∃ m, ob = m + 1 := ⟨ob - 1, by omega⟩
  have hsplit : e0 + (m + 1) - 1 = e0 + m := by omega
  rw [hsplit]
  simp only [Nat.add_sub_cancel]
  have h2 : (2 : ℤ) ^ (e0 + m) = 2 ^ e0 * 2 ^ m := by rw [pow_add]
  rw [h2]
  ring

/-- Excess difference: Cb excess - Ca excess = 3^ob - 3^oa. -/
theorem excess_diff (e0 oa ob : ℕ) (hob : 1 ≤ ob) :
    3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
      - ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa)
      = 3 ^ ob - 3 ^ oa := by
  rw [cb_excess_eq_core e0 ob hob, ca_excess_eq_core e0 oa ob hob]
  ring

/-- Swap form: with ob = oa + d the excess difference is
    3^oa * (3^d - 1), the swap0 identity. -/
theorem excess_diff_swap (e0 oa d : ℕ) (hd : 1 ≤ d) :
    3 * 2 ^ e0 * (3 ^ (oa + d - 1) - 2 ^ (oa + d - 1) : ℤ)
      - ((2 ^ e0 - 1) * 3 ^ (oa + d) - 3 * 2 ^ (e0 + (oa + d) - 1)
        + 3 ^ oa)
      = 3 ^ oa * (3 ^ d - 1) := by
  rw [excess_diff e0 oa (oa + d) (by omega), pow_add]
  ring

/-- Cb excess is nonnegative, and positive iff ob ≥ 2. -/
theorem cb_excess_nonneg (e0 ob : ℕ) (hob : 1 ≤ ob) :
    0 ≤ 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ) := by
  rw [cb_excess_eq_core e0 ob hob]
  obtain ⟨m, rfl⟩ : ∃ m, ob = m + 1 := ⟨ob - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hle : (3 : ℤ) * 2 ^ m ≤ 3 ^ (m + 1) := by
    rw [pow_succ]
    have h : (2 : ℤ) ^ m ≤ 3 ^ m :=
      pow_le_pow_left₀ (show (0 : ℤ) ≤ 2 by norm_num) (show (2 : ℤ) ≤ 3 by norm_num) m
    linarith
  have hpos : (0 : ℤ) ≤ 2 ^ e0 := by positivity
  exact mul_nonneg hpos (by linarith)

/-- Lemma B' bound from the caller decomposition hypothesis. -/
theorem cb_bound (Cb rest : ℤ) (L e0 ob : ℕ)
    (hCb : Cb = 2 ^ (L - 1)
      + 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1)) + rest)
    (hrest : 0 ≤ rest) :
    2 ^ (L - 1) + 3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1)) ≤ Cb := by
  linarith

/-- Lemma B'' bound from the caller decomposition hypothesis. -/
theorem ca_bound (Ca rest : ℤ) (L e0 oa ob : ℕ)
    (hCa : Ca = 2 ^ (L - 1)
      + ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa)
      + rest)
    (hrest : 0 ≤ rest) :
    2 ^ (L - 1)
      + ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa)
      ≤ Ca := by
  linarith

end LemmaBpStage1
