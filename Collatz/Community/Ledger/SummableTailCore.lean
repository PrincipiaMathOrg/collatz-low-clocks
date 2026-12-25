import Mathlib

/-!
# Summable tail of cofinally funded initial-clock receipts: abstract core

Part `lean-b71a3030274f`.  The explicit per-orientation tail bound
`40 * 2^c * (3/2)^ceil(5c/8) * (5/4)^7 * (4/5)^D` is geometric in
the depth `D` with ratio `4/5`, hence summable in `D`, with finite
partial sums bounded by five times the depth-zero term, and the
ceiling exponent is controlled by `ceil(5c/8) ≤ c + 1`.

Explicit remaining, not proved here: the parity-word permutation,
the budget inequality, the binomial polynomial at `3/2`, and the
`WalletOptimalInitialPorts` instantiation giving this bound for
genuine original-wallet debits at arbitrarily late donor clocks,
toward `noDivergentOrbit` / `noNontrivialCycle`.  Collatz is not
proved.
-/

namespace SummableTailCore

open scoped BigOperators

/-- The explicit per-orientation tail bound at clock parameter `c`
and depth `D`. -/
noncomputable def tailBound (c D : ℕ) : ℝ :=
  40 * 2 ^ c * (3 / 2 : ℝ) ^ ⌈(5 * c : ℝ) / 8⌉₊ * (5 / 4 : ℝ) ^ 7 *
    (4 / 5 : ℝ) ^ D

theorem tailBound_pos (c D : ℕ) : 0 < tailBound c D := by
  unfold tailBound
  positivity

/-- Depth step: each extra depth multiplies the bound by `4/5`. -/
theorem tailBound_succ (c D : ℕ) :
    tailBound c (D + 1) = (4 / 5 : ℝ) * tailBound c D := by
  unfold tailBound
  rw [pow_succ]
  ring

/-- The bound is strictly decreasing in depth. -/
theorem tailBound_lt_succ (c D : ℕ) :
    tailBound c (D + 1) < tailBound c D := by
  rw [tailBound_succ]
  have h := tailBound_pos c D
  linarith

/-- Summability in depth: geometric with ratio `4/5 < 1`. -/
theorem summable_tailBound (c : ℕ) :
    Summable (fun D : ℕ => tailBound c D) := by
  have h : Summable (fun D : ℕ => (4 / 5 : ℝ) ^ D) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 := h.mul_left (tailBound c 0)
  apply h2.congr
  intro D
  unfold tailBound
  ring

/-- Finite partial sums are at most five times the depth-zero term:
`∑_{D<n} (4/5)^D ≤ 1 / (1 - 4/5) = 5`. -/
theorem sum_tailBound_le (c n : ℕ) :
    ∑ D ∈ Finset.range n, tailBound c D ≤ 5 * tailBound c 0 := by
  have hgeom : ∑ D ∈ Finset.range n, (4 / 5 : ℝ) ^ D ≤ 5 := by
    rw [geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1)]
    have hpos : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ n := by positivity
    have heq : ((4 / 5 : ℝ) ^ n - 1) / (4 / 5 - 1)
        = 5 * (1 - (4 / 5 : ℝ) ^ n) := by
      field_simp
      ring
    rw [heq]
    nlinarith
  have hfact : ∑ D ∈ Finset.range n, tailBound c D
      = tailBound c 0 * ∑ D ∈ Finset.range n, (4 / 5 : ℝ) ^ D := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D _
    unfold tailBound
    ring
  rw [hfact]
  have h0 := (tailBound_pos c 0).le
  nlinarith [mul_le_mul_of_nonneg_left hgeom h0]

/-- Ceiling exponent control: `ceil(5c/8) ≤ c + 1`. -/
theorem ceil_five_eighths_le (c : ℕ) :
    ⌈(5 * c : ℝ) / 8⌉₊ ≤ c + 1 := by
  apply Nat.ceil_le.mpr
  have hc : (0 : ℝ) ≤ c := by exact_mod_cast Nat.zero_le c
  push_cast
  linarith

/-- Hence the clock factor is at most `40 * 2^c * (3/2)^(c+1) *
(5/4)^7`, a crude but explicit clock-only bound. -/
theorem tailBound_le_clock (c D : ℕ) :
    tailBound c D ≤
      40 * 2 ^ c * (3 / 2 : ℝ) ^ (c + 1) * (5 / 4 : ℝ) ^ 7 := by
  unfold tailBound
  have hpow : (3 / 2 : ℝ) ^ ⌈(5 * c : ℝ) / 8⌉₊ ≤ (3 / 2 : ℝ) ^ (c + 1) :=
    pow_le_pow_right₀ (by norm_num) (ceil_five_eighths_le c)
  have hD : (4 / 5 : ℝ) ^ D ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hbase : (0 : ℝ) ≤ 40 * 2 ^ c * (5 / 4 : ℝ) ^ 7 := by positivity
  calc 40 * 2 ^ c * (3 / 2 : ℝ) ^ ⌈(5 * c : ℝ) / 8⌉₊ * (5 / 4 : ℝ) ^ 7 *
        (4 / 5 : ℝ) ^ D
      ≤ 40 * 2 ^ c * (3 / 2 : ℝ) ^ (c + 1) * (5 / 4 : ℝ) ^ 7 * 1 := by
        apply mul_le_mul _ hD (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_left hpow
          (show (0 : ℝ) ≤ 40 * 2 ^ c by positivity)
        have := mul_le_mul_of_nonneg_right this
          (show (0 : ℝ) ≤ (5 / 4 : ℝ) ^ 7 by positivity)
        linarith [this]
    _ = 40 * 2 ^ c * (3 / 2 : ℝ) ^ (c + 1) * (5 / 4 : ℝ) ^ 7 := by ring

/-- Two orientations double the bound, still summable. -/
theorem summable_two_orientations (c : ℕ) :
    Summable (fun D : ℕ => 2 * tailBound c D) :=
  (summable_tailBound c).mul_left 2

end SummableTailCore
