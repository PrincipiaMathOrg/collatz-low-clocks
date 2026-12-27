import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace DiscountedTerminalHull

/-- Density interface: a hull count with density at most `1/8818`
of `N` (enumeration of the 24251 primitive forms is an unproved
input) satisfies the weaker `count < N/576` bound for `N > 0`,
and the discounted sum bound `S < 1/8800` is recorded. -/
theorem certificate {count N S : ℚ} (hN : 0 < N)
    (hdens : count ≤ N / 8818) (hS : S < 1 / 8800) :
    count < N / 576 ∧ S < 1 / 8800 := by
  refine ⟨?_, hS⟩
  have : N / 8818 < N / 576 := by
    apply div_lt_div_of_pos_left hN (by norm_num) (by norm_num)
  linarith

theorem count_mul_lt {count N : ℕ} (hN : 0 < N)
    (h : 8818 * count ≤ N) : 576 * count < N ∨ count = 0 := by
  by_cases hc : count = 0
  · exact Or.inr hc
  · left
    have hc1 : 1 ≤ count := Nat.one_le_iff_ne_zero.mpr hc
    nlinarith [h, hc1]

theorem sanity : (1 : ℚ) / 8818 < 1 / 576 := by norm_num

end DiscountedTerminalHull
