import Mathlib

/-!
# Physical ballot-block lower bound: abstract core

Part `lean-be99250740bc`.  Abstract ballot/binomial core for the
bound `binom(H-L, ceil((H-L) * log₃ 2)) / (H-L)`: the threshold
fraction satisfies `1/2 < log₃ 2 < 1`, so the ceiling index lies
in `(n/2, n]` for `n = H - L > 0`, the binomial coefficient is
positive, the ballot factor `(2k - n + 1) / (n + 1)` is positive,
and a distinct count at least `binom(n,k)/n` clears denominators
to `count * n ≥ binom(n,k)`.  The CRT shell conditions
`v ≡ 0 [MOD 3^30]`, `v ≡ 3 [MOD 64]` are compatible, witnessed
by `v = 27 * 3^30`.

Explicit remaining, not proved here: the finite ramp, parity/ballot
tools, CRT-shell retention of `9b-1` and `9O-1` through the full
physical bit clock, and the original tariff predicate on the
node-1958 Called ray, toward `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace BallotBlockCore

/-- Threshold fraction lower bound: `1/2 < log₃ 2`. -/
theorem half_lt_logb : (1 : ℝ) / 2 < Real.logb 3 2 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  have h : (3 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 3 := by
    rw [Real.sqrt_eq_rpow]
  rw [h]
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Threshold fraction upper bound: `log₃ 2 < 1`. -/
theorem logb_lt_one : Real.logb 3 2 < 1 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  norm_num

/-- Ceiling index bounds: for `n > 0`,
`n/2 < ceil(n * log₃ 2) ≤ n`. -/
theorem ceil_index_bounds {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / 2 < ⌈(n : ℝ) * Real.logb 3 2⌉₊ ∧
      ⌈(n : ℝ) * Real.logb 3 2⌉₊ ≤ n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · have h1 : (n : ℝ) / 2 < (n : ℝ) * Real.logb 3 2 := by
      have := mul_lt_mul_of_pos_left half_lt_logb hnR
      linarith
    exact h1.trans_le (Nat.le_ceil _)
  · apply Nat.ceil_le.mpr
    have h2 : (n : ℝ) * Real.logb 3 2 < n := by
      have := mul_lt_mul_of_pos_left logb_lt_one hnR
      simpa using this
    exact h2.le

/-- The ballot binomial coefficient is positive. -/
theorem choose_pos_of_index {n : ℕ} (hn : 0 < n) :
    0 < Nat.choose n ⌈(n : ℝ) * Real.logb 3 2⌉₊ :=
  Nat.choose_pos (ceil_index_bounds hn).2

/-- Ballot factor positivity above the halfway index. -/
theorem ballot_factor_pos {n k : ℕ} (hk : n < 2 * k) :
    0 < (2 * (k : ℝ) - n + 1) / (n + 1) := by
  apply div_pos _ (by positivity)
  have hkR : (n : ℝ) < 2 * k := by exact_mod_cast hk
  linarith

/-- Clearing denominators in the distinct-count lower bound. -/
theorem count_clear {count n k : ℕ} (hn : 0 < n)
    (h : (Nat.choose n k : ℝ) / n ≤ count) :
    Nat.choose n k ≤ count * n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hnR] at h
  have h' : (Nat.choose n k : ℝ) ≤ (count * n : ℕ) := by
    push_cast
    linarith
  exact_mod_cast h'

/-- CRT shell compatibility: `27 * 3^30` is `0 mod 3^30` and
`3 mod 64`, since `3^30 ≡ 57 [MOD 64]` and `27 * 57 = 1539
= 24 * 64 + 3`. -/
theorem crt_shell_witness :
    27 * 3 ^ 30 ≡ 0 [MOD 3 ^ 30] ∧ 27 * 3 ^ 30 ≡ 3 [MOD 64] := by
  constructor
  · exact Nat.modEq_zero_iff_dvd.mpr ⟨27, by ring⟩
  · have h30 : 3 ^ 30 ≡ 57 [MOD 64] := by decide
    have := Nat.ModEq.mul_left 27 h30
    refine this.trans ?_
    decide

/-- Retention algebra: if both `9b - 1` and `9O - 1` are retained
with a common positive clock factor, their difference scales by
the same factor. -/
theorem retention_difference {b O t : ℤ} :
    t * (9 * b - 1) - t * (9 * O - 1) = 9 * t * (b - O) := by ring

end BallotBlockCore
