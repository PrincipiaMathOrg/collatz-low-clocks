import Mathlib

namespace WXTradeoff

/-- Integer-inequality form of the `W_X` size tradeoff: if `1 ≤ W` and
`W < 9 * 2^tau * (2/3)^i0`, then `3^i0 < 9 * 2^(tau + i0)`.
This is the elementary core of `tau ≥ i0 * log2(3/2) - log2(9)`. -/
theorem tradeoff_int (W : ℝ) (tau i0 : ℕ) (hW1 : 1 ≤ W)
    (hW : W < 9 * 2 ^ tau * (2 / 3 : ℝ) ^ i0) :
    (3 : ℝ) ^ i0 < 9 * 2 ^ (tau + i0) := by
  have hpos : (0 : ℝ) < 3 ^ i0 := by positivity
  have h := lt_of_le_of_lt hW1 hW
  have key : (9 * 2 ^ tau * (2 / 3 : ℝ) ^ i0) * 3 ^ i0
      = 9 * 2 ^ (tau + i0) := by
    rw [div_pow, pow_add]
    field_simp
  have hmul := mul_lt_mul_of_pos_right h hpos
  rw [key] at hmul
  simpa using hmul

/-- `P ≥ 0` stage interface: stage integrality is the explicit hypothesis
`W = n` for a natural `n`, together with `0 < W`; this forces `1 ≤ W`,
and the size bound then gives the integer-inequality tradeoff. -/
theorem tradeoff_int_of_nat (W : ℝ) (n tau i0 : ℕ) (hWn : W = n)
    (hWpos : 0 < W) (hW : W < 9 * 2 ^ tau * (2 / 3 : ℝ) ^ i0) :
    (3 : ℝ) ^ i0 < 9 * 2 ^ (tau + i0) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · subst hn0
      simp [hWn] at hWpos
    · exact hn0
  have hW1 : (1 : ℝ) ≤ W := by
    rw [hWn]
    exact_mod_cast hn
  exact tradeoff_int W tau i0 hW1 hW

/-- `P < 0` valuation/grade interface: the imported grade bound is the
explicit hypothesis `157 * i0 ≤ 1000 * (tau + 1)`; it yields the explicit
constant bound `157/1000 * i0 - 1 ≤ tau`. -/
theorem tradeoff_neg_of_grade (tau i0 : ℕ)
    (h : 157 * i0 ≤ 1000 * (tau + 1)) :
    (157 : ℝ) / 1000 * i0 - 1 ≤ tau := by
  have h' : (157 : ℝ) * i0 ≤ 1000 * (tau + 1) := by exact_mod_cast h
  have htau : (0 : ℝ) ≤ tau := by positivity
  linarith

end WXTradeoff
