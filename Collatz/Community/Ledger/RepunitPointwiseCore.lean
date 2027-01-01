import Mathlib

/- Pointwise all-earlier-repunit obstruction, staged core
(part lean-d8d5eb25c744).

Exact pieces of the stated criterion: `3 ^ (8 * k + 5) = 19`
mod 32, i.e. `3 ^ n = -13` mod 32 on the class `n = 5` mod 8
(since `3 ^ 8 = 6561 = 1` mod 32 and `3 ^ 5 = 243 = 19`
mod 32); bound arithmetic `n >= 4 * J + 2`, `J >= 5` gives
`n >= 22` and `m < n`, `i, j <= J` gives `i + j <= 2 * J < n`;
the separation interface: values at distance at least
`13 * 3 ^ S` cannot meet under an error `< 13 * 3 ^ S`; and
the exact signed path value `-22 / 9 < 0`.

No purchase or buyer claim is made here, on or off the
power-window line. NOT established: the repunit states `Z_n`,
leading-term separation, earliest-odd correction bounds,
extension classes, or any transfer to noDivergentOrbit or
noNontrivialCycle. Collatz is not proved. -/

namespace CollatzConjecture.RepunitPointwiseCore

/-- The congruence class: `3 ^ (8k + 5) = 19 = -13` mod 32. -/
theorem three_pow_mod32 (k : ℕ) :
    (3 : ZMod 32) ^ (8 * k + 5) = 19 := by
  have h8 : (3 : ZMod 32) ^ 8 = 1 := by decide
  rw [pow_add, pow_mul, h8, one_pow, one_mul]
  decide

/-- Same class stated with `-13`. -/
theorem three_pow_eq_neg13 (k : ℕ) :
    (3 : ZMod 32) ^ (8 * k + 5) = -13 := by
  rw [three_pow_mod32]
  decide

/-- Bound arithmetic of the criterion. -/
theorem bound_arith {n J m i j : ℕ} (hJ : 5 ≤ J)
    (hn : 4 * J + 2 ≤ n) (hm : m < n) (hi : i ≤ J) (hj : j ≤ J) :
    22 ≤ n ∧ i + j < n ∧ m + 1 ≤ n := by
  omega

/-- Separation interface: distance at least `13 * 3 ^ S`
cannot be closed by an error below `13 * 3 ^ S`. -/
theorem separation_no_meet {a b e : ℝ} {S : ℕ}
    (hdist : 13 * 3 ^ S ≤ |a - b|) (herr : |e| < 13 * 3 ^ S) :
    a + e ≠ b := by
  intro h
  have h1 : |a - b| = |e| := by
    have : a - b = -e := by linarith
    rw [this, abs_neg]
  linarith

/-- Exact signed path value for the `d = 2` case. -/
theorem signed_path_neg : (-22 : ℝ) / 9 < 0 := by
  norm_num

/-- Normalized error threshold is positive at every scale. -/
theorem threshold_pos (S : ℕ) : (0 : ℝ) < 13 * 3 ^ S := by
  positivity

end CollatzConjecture.RepunitPointwiseCore
