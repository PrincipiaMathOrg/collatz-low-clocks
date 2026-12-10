import Mathlib

/-!
# The one-run word gives the lowest rational cycle of its shape (n-94c03b94fc §1)

A cycle with `L` odd letters, read from an odd element, has that element equal to
`c_w / g` with `c_w = ∑_{i<L} 3^(L-1-i) * 2^(s i)`, where `s 0 = 0 < s 1 < … < s (L-1)` are the
positions of the odd letters. Since `s i ≥ i`, `c_w ≥ 3^L - 2^L`, with equality exactly for the
one-run word `s i = i` (all odd letters first). So the one-run cycle of n-8e5cf37a97 is the lowest
cycle of its `(A, L)` shape.
-/

namespace CollatzConjecture.OneRunLowestCycle

open Finset

/-- The one-run value: `∑_{i<L} 3^(L-1-i) 2^i + 2^L = 3^L`. -/
theorem geom (L : ℕ) : (∑ i ∈ range L, 3 ^ (L - 1 - i) * 2 ^ i) + 2 ^ L = 3 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    have h : ∑ i ∈ range L, 3 ^ (L + 1 - 1 - i) * 2 ^ i =
        3 * ∑ i ∈ range L, 3 ^ (L - 1 - i) * 2 ^ i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have e : L + 1 - 1 - i = (L - 1 - i) + 1 := by omega
      rw [e, pow_succ]
      ring
    rw [h, show L + 1 - 1 - L = 0 by omega, pow_zero, one_mul, pow_succ 2 L, pow_succ 3 L, ← ih]
    ring

/-- Strictly increasing positions starting at `0` satisfy `i ≤ s i`. -/
theorem s_ge {L : ℕ} {s : ℕ → ℕ} (h0 : s 0 = 0) (hm : ∀ i, i + 1 < L → s i < s (i + 1)) :
    ∀ i, i < L → i ≤ s i := by
  intro i
  induction i with
  | zero => intro _; omega
  | succ i ih =>
    intro hi
    have a := ih (by omega)
    have b := hm i hi
    omega

/-- Every word of the shape has value at least the one-run value `3^L - 2^L`. -/
theorem lowest (L : ℕ) (s : ℕ → ℕ) (h0 : s 0 = 0) (hm : ∀ i, i + 1 < L → s i < s (i + 1)) :
    3 ^ L - 2 ^ L ≤ ∑ i ∈ range L, 3 ^ (L - 1 - i) * 2 ^ (s i) := by
  have g := geom L
  have le : ∑ i ∈ range L, 3 ^ (L - 1 - i) * 2 ^ i ≤
      ∑ i ∈ range L, 3 ^ (L - 1 - i) * 2 ^ (s i) := by
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (s_ge h0 hm i hi))
  omega

/-- Equality holds exactly for the one-run word. -/
theorem lowest_eq_iff (L : ℕ) (s : ℕ → ℕ) (h0 : s 0 = 0)
    (hm : ∀ i, i + 1 < L → s i < s (i + 1)) :
    ∑ i ∈ range L, 3 ^ (L - 1 - i) * 2 ^ (s i) = 3 ^ L - 2 ^ L ↔ ∀ i, i < L → s i = i := by
  have g := geom L
  constructor
  · intro heq i hi
    by_contra hne
    have gt : i < s i := lt_of_le_of_ne (s_ge h0 hm i hi) (Ne.symm hne)
    have lt : ∑ j ∈ range L, 3 ^ (L - 1 - j) * 2 ^ j <
        ∑ j ∈ range L, 3 ^ (L - 1 - j) * 2 ^ (s j) := by
      apply sum_lt_sum
      · intro j hj
        rw [mem_range] at hj
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (s_ge h0 hm j hj))
      · refine ⟨i, mem_range.mpr hi, ?_⟩
        exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by norm_num) gt) (by positivity)
    omega
  · intro hall
    have e : ∑ i ∈ range L, 3 ^ (L - 1 - i) * 2 ^ (s i) =
        ∑ i ∈ range L, 3 ^ (L - 1 - i) * 2 ^ i :=
      sum_congr rfl (fun i hi => by rw [hall i (mem_range.mp hi)])
    omega

end CollatzConjecture.OneRunLowestCycle
