import Mathlib

/-!
Subwedge overlap lower bound (conditional formalization).

Abstract interface for the right-angle subwedge martingale overlap bound:
the overlap is decomposed into `L` bin contributions, each bounded below
under the stated kernel hypotheses (explicit here). Summing the bins gives
the `c / L` overlap lower bound. No kernel estimate is proved here.
-/

namespace SubwedgeOverlapLowerBound

open Finset

/-- Bin form: if each of `L` overlap bins contributes at least `c / L ^ 2`
(kernel hypothesis) with `L > 0`, total overlap is at least `c / L`. -/
theorem overlap_ge_c_div_L {L : ℕ} {c : ℝ} {w : ℕ → ℝ}
    (hL : 0 < L)
    (hw : ∀ i ∈ range L, c / (L : ℝ) ^ 2 ≤ w i) :
    c / L ≤ ∑ i ∈ range L, w i := by
  have hsum : ∑ _i ∈ range L, c / (L : ℝ) ^ 2 ≤ ∑ i ∈ range L, w i :=
    sum_le_sum hw
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hL
  have heq : ∑ _i ∈ range L, c / (L : ℝ) ^ 2 = c / L := by
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp
  rwa [heq] at hsum

/-- Martingale form: if the overlap dominates a martingale value `M m`
at some step `m` and the kernel hypotheses give `M m ≥ c / L`, then the
overlap is at least `c / L`. -/
theorem overlap_ge_of_martingale {overlap c L : ℝ} {M : ℕ → ℝ} {m : ℕ}
    (hdom : M m ≤ overlap)
    (hM : c / L ≤ M m) :
    c / L ≤ overlap :=
  le_trans hM hdom

/-- Threshold form: a `c / L` overlap lower bound exceeding `t` forces
the overlap itself above `t`. -/
theorem overlap_gt_of_c_div_L_gt {overlap c L t : ℝ}
    (hover : c / L ≤ overlap)
    (ht : t < c / L) :
    t < overlap :=
  lt_of_lt_of_le ht hover

/-- Positivity form: for `c > 0` and `L > 0`, a `c / L` lower bound makes
the overlap strictly positive. -/
theorem overlap_pos {overlap c L : ℝ}
    (hc : 0 < c) (hL : 0 < L)
    (hover : c / L ≤ overlap) :
    0 < overlap :=
  lt_of_lt_of_le (div_pos hc hL) hover

end SubwedgeOverlapLowerBound
