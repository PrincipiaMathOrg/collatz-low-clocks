import Mathlib.Tactic

namespace CollatzConjecture.PredecessorCountTail

/-- Per-exponent bound from the part: `76 * (57/20)^e`. -/
def perEBound (e : ℕ) : ℚ := 76 * (57 / 20) ^ e

theorem perEBound_pos (e : ℕ) : 0 < perEBound e := by
  unfold perEBound
  positivity

/-- Ratio between successive exponent bounds is exactly `57/20`. -/
theorem perEBound_succ (e : ℕ) :
    perEBound (e + 1) = (57 / 20) * perEBound e := by
  unfold perEBound
  rw [pow_succ]
  ring

/-- Finite-bank union mass: if the count at each exponent `e < E`
    is at most the per-e bound, the total over the bank is at most
    the geometric sum, in closed form. -/
theorem union_mass_bound {E : ℕ} (count : ℕ → ℚ)
    (hcount : ∀ e, e < E → count e ≤ perEBound e) :
    ∑ e ∈ Finset.range E, count e
      ≤ 76 * (((57 / 20 : ℚ) ^ E - 1) / (57 / 20 - 1)) := by
  have hsum : ∑ e ∈ Finset.range E, count e
      ≤ ∑ e ∈ Finset.range E, perEBound e :=
    Finset.sum_le_sum (fun e he => hcount e (Finset.mem_range.mp he))
  refine hsum.trans_eq ?_
  unfold perEBound
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (57 / 20 : ℚ) ≠ 1) E]

/-- Simplified closed form: the union mass is at most
    `(1520/37) * ((57/20)^E - 1)`. -/
theorem union_mass_bound' {E : ℕ} (count : ℕ → ℚ)
    (hcount : ∀ e, e < E → count e ≤ perEBound e) :
    ∑ e ∈ Finset.range E, count e
      ≤ (1520 / 37) * ((57 / 20 : ℚ) ^ E - 1) := by
  have h := union_mass_bound count hcount
  refine h.trans_eq ?_
  norm_num
  ring

/-- Exact finite-bank mass identity. -/
theorem union_mass_exact (E : ℕ) :
    ∑ e ∈ Finset.range E, perEBound e
      = (1520 / 37) * ((57 / 20 : ℚ) ^ E - 1) := by
  unfold perEBound
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (57 / 20 : ℚ) ≠ 1) E]
  norm_num
  ring

end CollatzConjecture.PredecessorCountTail
