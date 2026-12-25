import Mathlib

/- Pointwise all-earlier-repunit obstruction, second staged
slice (part lean-d8d5eb25c744), deepening the landed
RepunitPointwiseCore remainder.  No purchase or buyer claim
is made here, on or off the power-window line.

New here: the full mod-32 class table
`3 ^ (8k + r) = (1, 3, 9, 27, 17, 19, 25, 11)` for
`r = 0..7` and every `k`, so the class `r = 5` value `19`
occurs for no other residue `r`; a two-sided separation
interface (errors on both sides with total below the
distance cannot meet); and sharpness of the separation
threshold (error exactly `13 * 3 ^ S` can meet, so the
strict inequality cannot be relaxed).

NOT established here: the repunit states, leading-term
separation, earliest-odd correction bounds, extension
classes, or any transfer to noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.RepunitPointwiseSecondCore

/-- Full mod-32 class table, every `k`. -/
theorem three_pow_table (k : ℕ) :
    (3 : ZMod 32) ^ (8 * k + 0) = 1
    ∧ (3 : ZMod 32) ^ (8 * k + 1) = 3
    ∧ (3 : ZMod 32) ^ (8 * k + 2) = 9
    ∧ (3 : ZMod 32) ^ (8 * k + 3) = 27
    ∧ (3 : ZMod 32) ^ (8 * k + 4) = 17
    ∧ (3 : ZMod 32) ^ (8 * k + 5) = 19
    ∧ (3 : ZMod 32) ^ (8 * k + 6) = 25
    ∧ (3 : ZMod 32) ^ (8 * k + 7) = 11 := by
  have h8 : (3 : ZMod 32) ^ 8 = 1 := by decide
  have key : ∀ r : ℕ, (3 : ZMod 32) ^ (8 * k + r)
      = (3 : ZMod 32) ^ r := by
    intro r
    rw [pow_add, pow_mul, h8, one_pow, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [key] <;> decide

/-- The value `19` occurs only at residue `5` mod `8`:
for `r < 8`, `3 ^ (8k + r) = 19` forces `r = 5`. -/
theorem eq_nineteen_iff {k r : ℕ} (hr : r < 8) :
    (3 : ZMod 32) ^ (8 * k + r) = 19 ↔ r = 5 := by
  have h8 : (3 : ZMod 32) ^ 8 = 1 := by decide
  have key : (3 : ZMod 32) ^ (8 * k + r)
      = (3 : ZMod 32) ^ r := by
    rw [pow_add, pow_mul, h8, one_pow, one_mul]
  rw [key]
  interval_cases r <;> decide

/-- Two-sided separation: errors on both sides whose
total is below the distance cannot meet. -/
theorem separation_two_sided {a b e f : ℝ} {S : ℕ}
    (hdist : 13 * 3 ^ S ≤ |a - b|)
    (herr : |e| + |f| < 13 * 3 ^ S) :
    a + e ≠ b + f := by
  intro h
  have h1 : |a - b| = |f - e| := by
    have heq : a - b = f - e := by linarith
    rw [heq]
  have h2 : |f - e| ≤ |f| + |e| := by
    calc |f - e| ≤ |f| + |-e| := abs_add_le f (-e)
      _ = |f| + |e| := by rw [abs_neg]
  linarith

/-- Threshold is sharp: an error of exactly
`13 * 3 ^ S` can close a gap of exactly `13 * 3 ^ S`,
so the strict error bound cannot be relaxed. -/
theorem threshold_sharp (S : ℕ) :
    ∃ a b e : ℝ, |a - b| = 13 * 3 ^ S ∧ |e| = 13 * 3 ^ S
      ∧ a + e = b := by
  have hnn : (0 : ℝ) ≤ 13 * 3 ^ S := by positivity
  refine ⟨0, 13 * 3 ^ S, 13 * 3 ^ S, ?_, ?_, by ring⟩
  · rw [zero_sub, abs_neg, abs_of_nonneg hnn]
  · exact abs_of_nonneg hnn

/-- Threshold grows without bound in `S`. -/
theorem threshold_unbounded (B : ℝ) :
    ∃ S : ℕ, B < 13 * 3 ^ S := by
  obtain ⟨S, hS⟩ := exists_nat_gt B
  refine ⟨S, ?_⟩
  have hgen : ∀ n : ℕ, (n : ℝ) ≤ 3 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hpos : (0 : ℝ) ≤ 3 ^ n := by positivity
      rw [pow_succ]
      push_cast
      have h1 : (1 : ℝ) ≤ 3 ^ n := by
        exact_mod_cast Nat.one_le_pow n 3 (by norm_num)
      linarith
  have h1 : (S : ℝ) ≤ 3 ^ S := hgen S
  have hS' : B < (S : ℝ) := hS
  nlinarith [h1, hS', pow_pos (show (0 : ℝ) < 3 by norm_num) S]

end CollatzConjecture.RepunitPointwiseSecondCore
