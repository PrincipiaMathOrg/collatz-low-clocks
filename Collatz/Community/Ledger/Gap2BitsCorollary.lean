import Mathlib

/- Bits corollary of Gap2MagnitudeInvariant (lean-ce3c852ee82b,
thinking-k n-0b25d8fdd7; invariant landed 5dd56b72 in lean-61cc).
From V * 3^Q <= 25672 * 2^(D+Q) and 25672 < 2^15, the weighted
value and V itself are below 2^(15+D+Q): the exact weak bits form
(bits(V) <= 15+D+Q in the consumer's reading, via V < 2^(15+D+Q)).
Arithmetic only, explicit hypotheses; census/DFS/Below/GAP-2
closure NOT claimed. -/

namespace Gap2BitsCorollary

/-- General form: V0 < 2^k lifts the invariant to a pure power of 2. -/
theorem weighted_lt_pow_two {V V0 D Q k : ℕ}
    (h : V * 3 ^ Q ≤ V0 * 2 ^ (D + Q)) (hV0 : V0 < 2 ^ k) :
    V * 3 ^ Q < 2 ^ (k + D + Q) := by
  have hpos : 0 < 2 ^ (D + Q) := by positivity
  calc V * 3 ^ Q ≤ V0 * 2 ^ (D + Q) := h
    _ < 2 ^ k * 2 ^ (D + Q) := mul_lt_mul_of_pos_right hV0 hpos
    _ = 2 ^ (k + D + Q) := by rw [← pow_add]; congr 1; ring

/-- Application form with V0 = 25672 < 2^15 = 32768. -/
theorem weighted_lt {V D Q : ℕ}
    (h : V * 3 ^ Q ≤ 25672 * 2 ^ (D + Q)) :
    V * 3 ^ Q < 2 ^ (15 + D + Q) :=
  weighted_lt_pow_two h (by norm_num)

/-- Weak bits form: V itself is below the same power of two. -/
theorem lt_pow_two {V D Q : ℕ}
    (h : V * 3 ^ Q ≤ 25672 * 2 ^ (D + Q)) :
    V < 2 ^ (15 + D + Q) := by
  have h1 : V ≤ V * 3 ^ Q := by
    conv_lhs => rw [← mul_one V]
    exact Nat.mul_le_mul le_rfl (Nat.one_le_pow Q 3 (by norm_num))
  exact lt_of_le_of_lt h1 (weighted_lt h)

/-- Shifted form matching maxbitsq bookkeeping: allowing 4 extra
bits and a next-block exponent q keeps V below 2^(19+D+Q+q). -/
theorem lt_pow_two_shifted {V D Q q : ℕ}
    (h : V * 3 ^ Q ≤ 25672 * 2 ^ (D + Q)) :
    V < 2 ^ (19 + D + Q + q) := by
  have hlt := lt_pow_two h
  have hle : 2 ^ (15 + D + Q) ≤ 2 ^ (19 + D + Q + q) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact lt_of_lt_of_le hlt hle

end Gap2BitsCorollary
