import Mathlib
import Collatz.Community.Ledger.FiniteDifferenceSize

/-!
# Binomial formula for iterated finite differences

`FiniteDifferenceSize.diff h u r` agrees with Mathlib's iterated forward difference
`(fwdDiff h)^[r] u`, hence
`diff h u r i = ∑ k ≤ r, (-1)^(r-k) C(r,k) u(i + k h)`.
-/

namespace CollatzConjecture.FiniteDifferenceBinom

open CollatzConjecture.FiniteDifferenceSize Finset

theorem eq_iter (h : ℕ) (u : ℕ → ℤ) : ∀ r i, diff h u r i = (fwdDiff h)^[r] u i := by
  intro r
  induction r with
  | zero => intro i; rfl
  | succ r ih =>
    intro i
    rw [Function.iterate_succ_apply']
    simp only [diff, fwdDiff, ih]

theorem binom (h : ℕ) (u : ℕ → ℤ) (r i : ℕ) :
    diff h u r i = ∑ k ∈ range (r + 1), ((-1 : ℤ) ^ (r - k) * r.choose k) • u (i + k • h) := by
  rw [eq_iter]
  rw [fwdDiff_iter_eq_sum_shift]

end CollatzConjecture.FiniteDifferenceBinom
