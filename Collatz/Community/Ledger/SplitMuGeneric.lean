import Mathlib

/-! Generic-mu telescope and ratio bound (delegate lean-08a939c87da7).

Abstract-conditional only: the per-block inequality and the
potential range bound are explicit hypotheses. No finite check,
no value of `log2 3`, no Gamma value, and no `mu = 0.51`
certification is asserted; the specializations below are pure
rational arithmetic. Nothing here proves Below or Collatz. -/

namespace SplitMuGeneric

open Finset

/-- Telescope: per-block inequalities sum to a global bound. -/
theorem telescope {A S : ℕ → ℤ} {Phi : ℕ → ℚ} {mu : ℚ} {n : ℕ}
    (h : ∀ i < n, (25 * (A i : ℚ) - 6 * (S i : ℚ)) + mu * (S i : ℚ)
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ range n, (A i : ℚ)
      ≤ (6 - mu) * ∑ i ∈ range n, (S i : ℚ) + Phi 0 - Phi n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    rw [sum_range_succ, sum_range_succ]
    linarith

/-- Ratio bound from the telescope plus a potential range bound. -/
theorem ratio_le {A S : ℕ → ℤ} {Phi : ℕ → ℚ} {mu R : ℚ} {n : ℕ}
    (h : ∀ i < n, (25 * (A i : ℚ) - 6 * (S i : ℚ)) + mu * (S i : ℚ)
      + Phi (i + 1) - Phi i ≤ 0)
    (hPhi : Phi 0 - Phi n ≤ R)
    (hS : 0 < ∑ i ∈ range n, (S i : ℚ)) :
    (∑ i ∈ range n, (A i : ℚ)) / (∑ i ∈ range n, (S i : ℚ))
      ≤ (6 - mu) / 25 + R / (25 * ∑ i ∈ range n, (S i : ℚ)) := by
  have ht := telescope h
  rw [div_le_iff₀ hS]
  have hS' : (∑ i ∈ range n, (S i : ℚ)) ≠ 0 := ne_of_gt hS
  have heq : ((6 - mu) / 25 + R / (25 * ∑ i ∈ range n, (S i : ℚ)))
        * ∑ i ∈ range n, (S i : ℚ)
      = ((6 - mu) * ∑ i ∈ range n, (S i : ℚ) + R) / 25 := by
    field_simp
  rw [heq]
  linarith

/-- Rational specializations, arithmetic only. -/
theorem ratio_specializations :
    (6 - 101 / 200 : ℚ) / 25 = 1099 / 5000
      ∧ (6 - 1 / 2 : ℚ) / 25 = 11 / 50
      ∧ (6 - 51 / 100 : ℚ) / 25 = 549 / 2500 := by
  norm_num

end SplitMuGeneric
