import Mathlib
import Collatz.Community.Ledger.QBCdeaMaxOverS
import Collatz.Community.Ledger.QBThreeOrderElimination

/-!
Q(B) CDEA elimination in diff notation for `2 / 3 ≤ c < 2`, `delta = 0, 1`.

This is the companion to the landed `QBCdeaMaxOverS` diff definitions:
`diffA = ACDE(s) - CDEA(s)` and `diffD = DEAC(s) - CDEA(s)` in that
file's notation, identified here with the landed three-order elimination
expressions.  The identification of these diffs with concrete beta order
values, and any max-over-`s` packaging, remain caller hypotheses; neither
open Collatz step is discharged here.
-/

namespace CollatzConjecture.QBCdeaCge23

open CollatzConjecture.QBCdeaMaxOverS
open CollatzConjecture.QBThreeOrderElimination

/-- The max-over-s `diffA` is the negative of the three-order
`CDEA - ACDE` expression. -/
theorem diffA_eq_neg_diffCdeaAcde (c A X Y U V : ℝ) :
    diffA c A X Y U V = -diffCdeaAcde c A X Y U V := by
  unfold diffA diffCdeaAcde
  ring

/-- The max-over-s `diffD` is exactly the three-order
`DEAC - CDEA` expression. -/
theorem diffD_eq_diffDeacCdea (c A X Y U V : ℝ) :
    diffD c A X Y U V = diffDeacCdea c A X Y U V := by
  unfold diffD diffDeacCdea
  ring

/-- General `delta ≤ 1` form: for `2 / 3 ≤ c < 2`, at least one of the
same-`s` partners ACDE/DEAC is not below CDEA, in diff notation.
Here `X = (1/2)^a`, `Y = (1/2)^(s+delta)`, `U = (3/2)^d`,
`V = (3/2)^s`, and `A = c + 2`. -/
theorem max_diff_nonneg {c : ℝ} (hc : 2 / 3 ≤ c) (hc2 : c < 2)
    (a d s delta : ℕ) (hdelta : delta ≤ 1) :
    0 ≤ max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)) := by
  have hX0 : (0 : ℝ) < (1 / 2 : ℝ) ^ a := by positivity
  have hX : (1 / 2 : ℝ) ^ a ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  rcases cdea_elim hc hc2 hX0 hX s delta hdelta with h | h
  · apply le_trans _ (le_max_left _ _)
    rw [diffA_eq_neg_diffCdeaAcde]
    exact neg_nonneg.mpr h
  · apply le_trans _ (le_max_right _ _)
    rw [diffD_eq_diffDeacCdea]
    exact h

/-- Delta-zero case. -/
theorem max_diff_nonneg_delta0 {c : ℝ} (hc : 2 / 3 ≤ c) (hc2 : c < 2)
    (a d s : ℕ) :
    0 ≤ max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 0))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 0))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)) :=
  max_diff_nonneg hc hc2 a d s 0 (by norm_num)

/-- Delta-one case. -/
theorem max_diff_nonneg_delta1 {c : ℝ} (hc : 2 / 3 ≤ c) (hc2 : c < 2)
    (a d s : ℕ) :
    0 ≤ max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 1))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 1))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)) :=
  max_diff_nonneg hc hc2 a d s 1 (by norm_num)

/-- Consumer form with the beta-value identifications as explicit caller
hypotheses: CDEA is at most the max of its same-`s` ACDE/DEAC partners
for `2 / 3 ≤ c < 2` and `delta ≤ 1`. -/
theorem cdea_le_max_partners {c cdea acde deac : ℝ}
    (hc : 2 / 3 ≤ c) (hc2 : c < 2) (a d s delta : ℕ)
    (hdelta : delta ≤ 1)
    (hidA : acde = cdea + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : deac = cdea + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)) :
    cdea ≤ max acde deac := by
  have h := max_diff_nonneg hc hc2 a d s delta hdelta
  rcases le_max_iff.mp h with hA | hD
  · exact le_trans (by rw [hidA]; exact le_add_of_nonneg_right hA) (le_max_left _ _)
  · exact le_trans (by rw [hidD]; exact le_add_of_nonneg_right hD) (le_max_right _ _)

end CollatzConjecture.QBCdeaCge23
