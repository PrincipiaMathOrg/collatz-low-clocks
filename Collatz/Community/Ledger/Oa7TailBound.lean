import Mathlib

/- OA7 boundary tail-estimate abstract chunk for the
   lean-f2b0a50c1ba2 successor chain (lean-f prep,
   do-not-submit until Oa7GapBound lands). Source paper
   note n-233a71d896: A_K - A_j <= 2^{-G_{j+1}} 3^{j+1}
   sum_{r<K-j} (3/2)^r using G_i >= G_{j+1} + i - j - 1.
   This file proves the abstract termwise/tail steps only;
   finite E-type enumeration is NOT in this file.
   Hypotheses explicit; absorption NOT asserted. -/

namespace Collatz.Community.Ledger.Oa7TailBound

open Finset

/-- A tail term with a larger gap exponent is smaller:
    `Gn + r ≤ G` gives `3^m / 2^G ≤ 3^m / 2^{Gn+r}`. -/
theorem term_le_of_gap {m Gn r G : ℕ} (h : Gn + r ≤ G) :
    (3 : ℚ) ^ m / (2 : ℚ) ^ G ≤ (3 : ℚ) ^ m / (2 : ℚ) ^ (Gn + r) := by
  gcongr
  norm_num

/-- Closed form of the dominating tail sum. -/
theorem tail_eq (j Gn n : ℕ) :
    ∑ r ∈ Finset.range n, (3 : ℚ) ^ (j + 1 + r) / (2 : ℚ) ^ (Gn + r)
      = (3 : ℚ) ^ (j + 1) / (2 : ℚ) ^ Gn
        * ∑ r ∈ Finset.range n, (3 / 2 : ℚ) ^ r := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [pow_add, pow_add, div_pow]
  field_simp
  ring

/-- Tail bound from a termwise bound. -/
theorem tail_le_of_termwise {a : ℕ → ℚ} {j Gn n : ℕ}
    (h : ∀ r ∈ Finset.range n,
      a r ≤ (3 : ℚ) ^ (j + 1 + r) / (2 : ℚ) ^ (Gn + r)) :
    ∑ r ∈ Finset.range n, a r
      ≤ (3 : ℚ) ^ (j + 1) / (2 : ℚ) ^ Gn
        * ∑ r ∈ Finset.range n, (3 / 2 : ℚ) ^ r := by
  rw [← tail_eq]
  exact Finset.sum_le_sum h

/-- The dominating tail is nonnegative. -/
theorem tail_nonneg (j Gn n : ℕ) :
    0 ≤ (3 : ℚ) ^ (j + 1) / (2 : ℚ) ^ Gn
      * ∑ r ∈ Finset.range n, (3 / 2 : ℚ) ^ r := by
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro r _
  positivity

/-- Empty tail is zero. -/
theorem tail_zero (j Gn : ℕ) :
    ∑ r ∈ Finset.range 0, (3 : ℚ) ^ (j + 1 + r) / (2 : ℚ) ^ (Gn + r)
      = 0 := by
  simp

/-- One-term tail. -/
theorem tail_one (j Gn : ℕ) :
    ∑ r ∈ Finset.range 1, (3 : ℚ) ^ (j + 1 + r) / (2 : ℚ) ^ (Gn + r)
      = (3 : ℚ) ^ (j + 1) / (2 : ℚ) ^ Gn := by
  simp

/-- Tail bound with the geometric sum replaced by its
    closed-form upper bound `2 * (3/2)^n`. -/
theorem tail_le_closed {a : ℕ → ℚ} {j Gn n : ℕ}
    (h : ∀ r ∈ Finset.range n,
      a r ≤ (3 : ℚ) ^ (j + 1 + r) / (2 : ℚ) ^ (Gn + r))
    (hgeom : ∑ r ∈ Finset.range n, (3 / 2 : ℚ) ^ r
      ≤ 2 * (3 / 2 : ℚ) ^ n) :
    ∑ r ∈ Finset.range n, a r
      ≤ (3 : ℚ) ^ (j + 1) / (2 : ℚ) ^ Gn * (2 * (3 / 2 : ℚ) ^ n) := by
  refine le_trans (tail_le_of_termwise h) ?_
  apply mul_le_mul_of_nonneg_left hgeom (by positivity)

/-- Absolute tail bound: if `|u| / 2^s ≤ |u| / 2^{Gn}`
    (from `Gn ≤ s`) and the tail bound above holds, then
    the combined error is at most the stated constant
    over `2^{Gn}`. Abstract combine step only. -/
theorem error_le {tail u C : ℚ} {Gn s : ℕ} (hGn : Gn ≤ s)
    (htail : tail ≤ C / (2 : ℚ) ^ Gn) :
    tail + |u| / (2 : ℚ) ^ s ≤ (C + |u|) / (2 : ℚ) ^ Gn := by
  have h1 : |u| / (2 : ℚ) ^ s ≤ |u| / (2 : ℚ) ^ Gn := by
    gcongr
    norm_num
  rw [add_div]
  linarith

end Collatz.Community.Ledger.Oa7TailBound
