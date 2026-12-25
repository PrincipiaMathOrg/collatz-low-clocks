import Mathlib

/- Finite-core slack affine budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackDiffGeneric lands).
   Consumer: Ellison finite core / slack finite checks:
   affine transforms of finite block families. Abstract
   rational algebra only; no external constant, absorption
   NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackAffineGeneric

open Finset

variable {ι : Type*} {s : Finset ι} {a b : ι → ℚ}

/-- Affine transform total: scale the total, add count times
    the shift. -/
theorem sum_affine_eq (c d : ℚ) :
    ∑ i ∈ s, (c * a i + d)
      = c * (∑ i ∈ s, a i) + s.card * d := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul]

/-- Pure shift total. -/
theorem sum_add_const_eq (d : ℚ) :
    ∑ i ∈ s, (a i + d) = (∑ i ∈ s, a i) + s.card * d := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Nonnegative scale and a pointwise budget give an affine
    total budget. -/
theorem sum_affine_le_budget {c d : ℚ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, a i ≤ b i) :
    ∑ i ∈ s, (c * a i + d) ≤ ∑ i ∈ s, (c * b i + d) := by
  apply Finset.sum_le_sum
  intro i hi
  have := mul_le_mul_of_nonneg_left (h i hi) hc
  linarith

/-- Affine transform of a constant family. -/
theorem sum_affine_const_eq (c d e : ℚ) :
    ∑ _i ∈ s, (c * e + d) = s.card * (c * e + d) := by
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Two affine transforms compose on totals. -/
theorem sum_affine_comp_eq (c d e f : ℚ) :
    ∑ i ∈ s, (e * (c * a i + d) + f)
      = (e * c) * (∑ i ∈ s, a i) + s.card * (e * d + f) := by
  have h1 : ∀ i ∈ s, e * (c * a i + d) + f
      = (e * c) * a i + (e * d + f) := by
    intro i _
    ring
  rw [Finset.sum_congr rfl h1, sum_affine_eq]

/-- Shift by zero is the identity on totals. -/
theorem sum_add_zero_eq :
    ∑ i ∈ s, (a i + 0) = ∑ i ∈ s, a i := by
  simp

/-- Scale by one is the identity on totals. -/
theorem sum_one_mul_eq :
    ∑ i ∈ s, (1 * a i) = ∑ i ∈ s, a i := by
  simp

/-- Nonnegative affine blocks under a nonnegative scale and
    shift of nonnegative blocks total nonnegative. -/
theorem sum_affine_nonneg {c d : ℚ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ i ∈ s, 0 ≤ a i) :
    0 ≤ ∑ i ∈ s, (c * a i + d) := by
  apply Finset.sum_nonneg
  intro i hi
  have := mul_nonneg hc (h i hi)
  linarith

end Collatz.Community.Ledger.FiniteCoreSlackAffineGeneric
