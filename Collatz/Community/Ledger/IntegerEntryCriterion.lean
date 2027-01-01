import Mathlib

/-
Integer entry criterion (abstract) for the part
"Integer entry criterion abstract" (lean-4f8c007a6bb6).

Goal text: "L=w+l and e^q*2^S(e)<=C implies integer entry under
stated definitions formalize.  Why: Serves first-price signed tail
elimination toward noDivergentOrbit/noNontrivialCycle."

Honest scope: the definitions of S(e), w, l, q, C and "integer entry"
from the source part are not attached to this part.  This file states
the entry predicate explicitly (an integer in [L, C+1]) and proves the
abstract criterion: the exponential bound exp(q) * 2^S ≤ C with
q ≥ 0 forces 2^S ≤ C and S ≤ logb 2 C, and L = w + l ≤ C yields an
integer entry.  Identification with the signed-tail definitions
remains unproved; no callback is discharged here.
-/

namespace CollatzConjecture.IntegerEntryCriterion

/-- Integer entry at level `L` under cap `C`: some integer lies in
`[L, C + 1]`. -/
def IntegerEntry (L C : ℝ) : Prop :=
  ∃ n : ℤ, L ≤ n ∧ (n : ℝ) ≤ C + 1

/-- The exponential bound with `q ≥ 0` forces `2 ^ S ≤ C`, since
`exp q ≥ 1`. -/
theorem pow_two_le_of_exp_mul_le {q C : ℝ} {S : ℕ}
    (hq : 0 ≤ q) (h : Real.exp q * 2 ^ S ≤ C) :
    (2 : ℝ) ^ S ≤ C := by
  have hexp : (1 : ℝ) ≤ Real.exp q := Real.one_le_exp hq
  have hpos : (0 : ℝ) ≤ 2 ^ S := by positivity
  calc (2 : ℝ) ^ S = 1 * 2 ^ S := by ring
    _ ≤ Real.exp q * 2 ^ S :=
        mul_le_mul_of_nonneg_right hexp hpos
    _ ≤ C := h

/-- Hence `S ≤ logb 2 C` whenever the bound holds (so `C > 0`). -/
theorem S_le_logb {q C : ℝ} {S : ℕ}
    (hq : 0 ≤ q) (h : Real.exp q * 2 ^ S ≤ C) :
    (S : ℝ) ≤ Real.logb 2 C := by
  have h2 := pow_two_le_of_exp_mul_le hq h
  have hC : (0 : ℝ) < C :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 ^ S) h2
  rw [Real.le_logb_iff_rpow_le (by norm_num) hC]
  rw [Real.rpow_natCast]
  exact h2

/-- Sharper form keeping `q`: `S * log 2 + q ≤ log C`. -/
theorem S_mul_log_add_le {q C : ℝ} {S : ℕ}
    (h : Real.exp q * 2 ^ S ≤ C) :
    (S : ℝ) * Real.log 2 + q ≤ Real.log C := by
  have hpos : (0 : ℝ) < Real.exp q * 2 ^ S := by positivity
  have hC : (0 : ℝ) < C := lt_of_lt_of_le hpos h
  have := Real.log_le_log hpos h
  rw [Real.log_mul (Real.exp_ne_zero q) (by positivity),
    Real.log_exp, Real.log_pow] at this
  linarith [this]

/-- `L = w + l ≤ C` yields an integer entry: take `n = ⌈L⌉`. -/
theorem integer_entry_of_le {w l C : ℝ} (h : w + l ≤ C) :
    IntegerEntry (w + l) C := by
  refine ⟨⌈w + l⌉, Int.le_ceil _, ?_⟩
  have hceil : (⌈w + l⌉ : ℝ) < (w + l) + 1 := Int.ceil_lt_add_one _
  linarith [hceil, h]

/-- Combined criterion as stated in the goal: if `L = w + l`,
`exp q * 2 ^ S ≤ C` with `q ≥ 0`, and `L ≤ 2 ^ S`, then there is an
integer entry at level `L` under cap `C`, and `S ≤ logb 2 C`. -/
theorem integer_entry_criterion {w l q C : ℝ} {S : ℕ}
    (hq : 0 ≤ q) (hbound : Real.exp q * 2 ^ S ≤ C)
    (hL : w + l ≤ 2 ^ S) :
    IntegerEntry (w + l) C ∧ (S : ℝ) ≤ Real.logb 2 C := by
  have h2 := pow_two_le_of_exp_mul_le hq hbound
  exact ⟨integer_entry_of_le (le_trans hL h2),
    S_le_logb hq hbound⟩

/-- Contrapositive: no integer entry at level `w + l` under cap `C`
forces `C < w + l`, so the exponential bound must fail whenever
`w + l ≤ 2 ^ S` and `q ≥ 0`. -/
theorem bound_fails_of_no_entry {w l q C : ℝ} {S : ℕ}
    (hq : 0 ≤ q) (hL : w + l ≤ 2 ^ S)
    (hno : ¬ IntegerEntry (w + l) C) :
    C < Real.exp q * 2 ^ S := by
  by_contra hle
  push_neg at hle
  exact hno (integer_entry_criterion hq hle hL).1

end CollatzConjecture.IntegerEntryCriterion
