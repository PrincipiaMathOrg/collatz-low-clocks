import Mathlib
import Collatz.Community.Ledger.QBCdeaMaxOverS
import Collatz.Community.Ledger.QBCdeaMaxOverSAssemblyExt
import Collatz.Community.Ledger.QBCdeaCge23

/-!
Final diff-notation assembly of the delta = 0, 1 CDEA sharp thresholds:
for `thr_delta ≤ c < 2`, `max (max diffA diffD) diffM ≥ 0` for all
`a d s`, combining the landed assembly extension (`c ≤ 2 / 3`) with the
landed `QBCdeaCge23` elimination (`2 / 3 ≤ c < 2`).

Beta identification and max-over-`s` packaging remain caller hypotheses;
neither open Collatz step is discharged here.
-/

namespace CollatzConjecture.QBCdeaCombined

open CollatzConjecture.QBCdeaMaxOverS
open CollatzConjecture.QBCdeaMaxOverSAssemblyExt
open CollatzConjecture.QBCdeaCge23

/-- Delta-zero combined threshold: `32 / 117 ≤ c < 2`. -/
theorem combined_delta0 {a d s : ℕ} {c : ℝ}
    (hc1 : 32 / 117 ≤ c) (hc2 : c < 2) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) a) := by
  rcases le_or_gt c (2 / 3) with hc | hc
  · exact assembly_delta0_all hc1 hc
  · have h := max_diff_nonneg_delta0 (le_of_lt hc) hc2 a d s
    simp only [Nat.add_zero] at h
    exact le_trans h (le_max_left _ _)

/-- Delta-one combined threshold: `4886 / 30501 ≤ c < 2`. -/
theorem combined_delta1 {a d s : ℕ} {c : ℝ}
    (hc1 : 4886 / 30501 ≤ c) (hc2 : c < 2) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 1))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 1))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) a) := by
  rcases le_or_gt c (2 / 3) with hc | hc
  · exact assembly_delta1_all hc1 hc
  · have h := max_diff_nonneg_delta1 (le_of_lt hc) hc2 a d s
    exact le_trans h (le_max_left _ _)

/-- Consumer packaging, delta = 0: with the diff identifications as
explicit caller hypotheses, CDEA is at most the max of ACDE, DEAC and
the tail value for `32 / 117 ≤ c < 2`. -/
theorem cdea_le_max_of_diffs_delta0 {a d s : ℕ} {c cdea acde deac mval : ℝ}
    (hc1 : 32 / 117 ≤ c) (hc2 : c < 2)
    (hidA : acde = cdea + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : deac = cdea + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : mval = cdea + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    cdea ≤ max (max acde deac) mval := by
  have h := combined_delta0 (a := a) (d := d) (s := s) hc1 hc2
  rcases le_max_iff.mp h with h | hM
  · rcases le_max_iff.mp h with hA | hD
    · exact le_trans
        (le_trans (by rw [hidA]; exact le_add_of_nonneg_right hA)
          (le_max_left _ _)) (le_max_left _ _)
    · exact le_trans
        (le_trans (by rw [hidD]; exact le_add_of_nonneg_right hD)
          (le_max_right _ _)) (le_max_left _ _)
  · exact le_trans (by rw [hidM]; exact le_add_of_nonneg_right hM)
      (le_max_right _ _)

/-- Consumer packaging, delta = 1: with the diff identifications as
explicit caller hypotheses, CDEA is at most the max of ACDE, DEAC and
the tail value for `4886 / 30501 ≤ c < 2`. -/
theorem cdea_le_max_of_diffs_delta1 {a d s : ℕ} {c cdea acde deac mval : ℝ}
    (hc1 : 4886 / 30501 ≤ c) (hc2 : c < 2)
    (hidA : acde = cdea + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + 1)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : deac = cdea + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + 1)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : mval = cdea + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    cdea ≤ max (max acde deac) mval := by
  have h := combined_delta1 (a := a) (d := d) (s := s) hc1 hc2
  rcases le_max_iff.mp h with h | hM
  · rcases le_max_iff.mp h with hA | hD
    · exact le_trans
        (le_trans (by rw [hidA]; exact le_add_of_nonneg_right hA)
          (le_max_left _ _)) (le_max_left _ _)
    · exact le_trans
        (le_trans (by rw [hidD]; exact le_add_of_nonneg_right hD)
          (le_max_right _ _)) (le_max_left _ _)
  · exact le_trans (by rw [hidM]; exact le_add_of_nonneg_right hM)
      (le_max_right _ _)

end CollatzConjecture.QBCdeaCombined
