import Mathlib

/-! Upward variation identity (delegate lean-39a6b7aa8a94,
thinking-f, audit n-5f918e8a62). Abstract finite algebra:
upward variation of a real sequence over range m equals
(total variation + endpoint increment) / 2. Persistence is
NOT established. -/

namespace CollatzConjecture.UpwardVariation

open Finset

/-- Pointwise: positive part is half of absolute value plus itself. -/
theorem max_zero_eq (x : Real) : max x 0 = (|x| + x) / 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, abs_of_nonneg hx]; ring
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right hx', abs_of_nonpos hx']; ring

/-- Upward variation identity over `range m`. -/
theorem upward_variation (a : Nat -> Real) (m : Nat) :
    (∑ k ∈ Finset.range m, max (a (k + 1) - a k) 0)
      = ((∑ k ∈ Finset.range m, |a (k + 1) - a k|) + a m - a 0) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
        max_zero_eq (a (m + 1) - a m)]
      ring

/-- Corollary: TV and endpoint bounds bound upward variation. -/
theorem upward_variation_le (a : Nat -> Real) (m : Nat) {T R : Real}
    (hTV : (∑ k ∈ Finset.range m, |a (k + 1) - a k|) ≤ T)
    (hend : a m - a 0 ≤ R) :
    (∑ k ∈ Finset.range m, max (a (k + 1) - a k) 0) ≤ (T + R) / 2 := by
  rw [upward_variation a m]
  linarith [hTV, hend]

#print axioms upward_variation
#print axioms upward_variation_le

end CollatzConjecture.UpwardVariation
