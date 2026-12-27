import Collatz.Community.Ledger.Row314SmallerTransfers
import Collatz.Community.Ledger.Row314ReverseTernary

/-!
# PairSmall ⇒ Inside (unfolded), and a ternary subprogression of row 82 mod 288

`InsideForm x B` is, word for word, the body of `Row314BudgetBasin.Inside x B`
(that file lives in `Collatz.Ledger` and cannot be imported next to the Community
tree without a name clash on `Row314BatchSiblingCircuits`). Any file that imports
both gets `Row314BudgetBasin.Inside b b` from these theorems by `id`.

* `inside_of_pairSmall`: `PairSmall (2^4096*196609) b → InsideForm b b`.
* `ternary_class_inside`: there are `m r` with `InsideForm b b` and `b % 288 = 82`
  for every `b = 82 + 576*(r + 3^m*z)` (from `Row314ReverseTernary.pair`).
-/

namespace CollatzConjecture.Row314PairSmallInside
open Function Row314SmallerTransfers
set_option exponentiation.threshold 10000

/-- Same body as `Row314BudgetBasin.Inside`. -/
def InsideForm (x B : ℕ) : Prop :=
  ∃ a b : ℕ, Meets x a ∧ Meets (9*x-1) b ∧ 0<a ∧ 0<b ∧
    2^4096*(196609*max a b)≤B

theorem inside_of_pairSmall {b : ℕ}
    (h : Row314ReverseTernary.PairSmall (2^4096*196609) b) : InsideForm b b := by
  obtain ⟨x, y, i, j, xp, yp, xe, ye, hlt⟩ := h
  refine ⟨x, y, ⟨0, i, by rw [Function.iterate_zero_apply, xe]⟩,
    ⟨0, j, by rw [Function.iterate_zero_apply, ye]⟩, xp, yp, ?_⟩
  rw [← Nat.mul_assoc]
  exact hlt.le

theorem ternary_class_inside :
    ∃ m r : ℕ, ∀ z, (82+576*(r+3^m*z)) % 288 = 82 ∧
      InsideForm (82+576*(r+3^m*z)) (82+576*(r+3^m*z)) := by
  obtain ⟨m, r, h⟩ := Row314ReverseTernary.pair (a := 82) (s := 576) (by decide) (by decide)
    (2^4096*196609)
  refine ⟨m, r, fun z => ⟨?_, inside_of_pairSmall (h z)⟩⟩
  generalize r + 3 ^ m * z = n
  omega

end CollatzConjecture.Row314PairSmallInside
