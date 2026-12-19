import Mathlib

/-!
# Weighted binomial tail for the negative shell sum (n-44e78e9066)

`(3/2)^j · ∑_{j<h≤t} C(t,h) ≤ (5/2)^t`, hence the high-odd shell term
`∑_{j<h≤t} C(t,h) / 2^t ≤ (5/4)^t (3/2)^(-j)`; with `j = ⌊3t/5⌋` this is the
`(3125/3456)^(t/5)` decay of the note.
-/

namespace CollatzConjecture.NegativeShellTailWeight


open Finset

theorem weighted_tail (t j : ℕ) :
    (3 / 2 : ℝ) ^ j * ∑ h ∈ Ioc j t, (t.choose h : ℝ) ≤ (5 / 2) ^ t := by
  have hfull : ∑ h ∈ range (t + 1), (t.choose h : ℝ) * (3 / 2) ^ h = (5 / 2) ^ t := by
    have := (add_pow (3 / 2 : ℝ) 1 t).symm
    rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at this
    rw [← this]
    refine sum_congr rfl fun h _ => ?_
    rw [one_pow, mul_one, mul_comm]
  rw [mul_sum, ← hfull]
  calc ∑ h ∈ Ioc j t, (3 / 2 : ℝ) ^ j * (t.choose h : ℝ)
      ≤ ∑ h ∈ Ioc j t, (t.choose h : ℝ) * (3 / 2) ^ h := by
        refine sum_le_sum fun h hh => ?_
        have := (mem_Ioc.1 hh).1
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) this.le)
          (Nat.cast_nonneg _)
    _ ≤ ∑ h ∈ range (t + 1), (t.choose h : ℝ) * (3 / 2) ^ h := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro h hh; exact mem_range.2 (by have := (mem_Ioc.1 hh).2; omega)
        · intro h _ _; positivity

/-- Normalized form: `∑_{j<h≤t} C(t,h) / 2^t ≤ (5/4)^t / (3/2)^j`. -/
theorem tail_div_pow_le (t j : ℕ) :
    (∑ h ∈ Ioc j t, (t.choose h : ℝ)) / 2 ^ t ≤ (5 / 4) ^ t / (3 / 2) ^ j := by
  have h := weighted_tail t j
  have h1 : (0 : ℝ) < (3 / 2) ^ j := by positivity
  have h2 : (0 : ℝ) < 2 ^ t := by positivity
  rw [div_le_div_iff₀ h2 h1]
  have e : (5 / 4 : ℝ) ^ t * 2 ^ t = (5 / 2) ^ t := by rw [← mul_pow]; norm_num
  rw [e]; linarith

end CollatzConjecture.NegativeShellTailWeight
