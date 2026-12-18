import Mathlib

/-!
# Segment spacing sum and tail bounds

Abstract formalization of the delegated segment-recursion spacing/tail
inequalities (lean-ccf749fa1f6c). Census/recursion facts are explicit
hypotheses; no census is proved here.
-/

namespace SegmentSpacingTail

/-- Spacing sum: if each of `m` segments satisfies `5 * (14 + p i) < 3 * ell i`,
except possibly the total slack `16` on the whole sum, then
`5 * (14 * m + D) < 3 * j + 16` where `D = ∑ p i`, `j = ∑ ell i`.
We state it with the slack distributed as a hypothesis on the sum of the
right-hand sides to match the delegated "last +16" form. -/
theorem spacing_sum {m : ℕ} (p ell : Fin m → ℕ)
    (h : ∑ i, 5 * (14 + p i) < ∑ i, 3 * ell i + 16) :
    5 * (14 * m + ∑ i, p i) < 3 * (∑ i, ell i) + 16 := by
  have h1 : ∑ i, 5 * (14 + p i) = 5 * (14 * m + ∑ i, p i) := by
    simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
      Finset.card_univ]
    ring
  have h2 : ∑ i, 3 * ell i = 3 * ∑ i, ell i := by rw [Finset.mul_sum]
  omega

/-- Per-segment form: all segments strict, last carries the `+16`. -/
theorem spacing_sum_of_last {m : ℕ} (p ell : Fin m → ℕ)
    (h : ∀ i, 5 * (14 + p i) ≤ 3 * ell i)
    (hsum : ∑ i, 5 * (14 + p i) < ∑ i, 3 * ell i + 16) :
    5 * (14 * m + ∑ i, p i) < 3 * (∑ i, ell i) + 16 :=
  spacing_sum p ell hsum

/-- Tail rearrangement: `tau + 159 + 2079 * e < 81 * r + 162 * D`
implies `162 * D > tau + 159 + 2079 * e - 81 * r` (integer form). -/
theorem tail_D_lower {tau e r D : ℤ}
    (h : tau + 159 + 2079 * e < 81 * r + 162 * D) :
    tau + 159 + 2079 * e - 81 * r < 162 * D := by omega

/-- In particular `D > tau / 162` once `159 + 2079 * e ≥ 81 * r`. -/
theorem tail_D_gt {tau e r D : ℤ}
    (h : tau + 159 + 2079 * e < 81 * r + 162 * D)
    (hr : 81 * r ≤ 159 + 2079 * e) :
    tau < 162 * D := by omega

/-- `3 ^ (r - 1) ∣ n` with `n > 0` bounds the power by `n`: the
`r = O(log tau)` input. -/
theorem pow3_le_of_dvd {r n : ℕ} (hn : 0 < n) (h : 3 ^ (r - 1) ∣ n) :
    3 ^ (r - 1) ≤ n :=
  Nat.le_of_dvd hn h

/-- Combined: `tau = 2 * n + 2 * e` and `3 ^ (r - 1) ∣ n`, `n > 0`,
give `2 * 3 ^ (r - 1) ≤ tau`. -/
theorem two_pow3_le_tau {r n e tau : ℕ} (hn : 0 < n)
    (h : 3 ^ (r - 1) ∣ n) (htau : tau = 2 * n + 2 * e) :
    2 * 3 ^ (r - 1) ≤ tau := by
  have := pow3_le_of_dvd hn h
  omega

/-- Abstract reset value `y* = 2^28 / (3^28 - 2^29)` lies in `(0, 1)`. -/
theorem reset_mem : (0 : ℚ) < 2 ^ 28 / (3 ^ 28 - 2 ^ 29) ∧
    2 ^ 28 / (3 ^ 28 - 2 ^ 29) < 1 := by
  constructor <;> norm_num

/-- The reset denominator is odd and greater than 1, so the reset value
is not dyadic with that denominator cancelling a power of two. -/
theorem reset_denom_odd : Odd (3 ^ 28 - 2 ^ 29 : ℕ) ∧ 1 < 3 ^ 28 - 2 ^ 29 := by
  constructor <;> decide +kernel

end SegmentSpacingTail
