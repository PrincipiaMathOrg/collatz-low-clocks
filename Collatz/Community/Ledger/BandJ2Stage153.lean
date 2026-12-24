import Mathlib
import Collatz.Community.Ledger.BandJ2Stage152
import Collatz.Community.Ledger.BandJ2Stage149
import Collatz.Community.Ledger.BandJ2Stage86

/-! Stage153 lean-282e40ac071f DO NOT SUBMIT until stage152 verdict:
forall full corner package, m=6,a=1,c=-1 specialization of stage149. Instantiation bridge only;
gap_other assembly over all pairs/i, concrete CDEA predicate
identification, persistence, gamma, StepOnS NOT established. -/
namespace BandJ2Stage153

open BandJ2Stage149 BandJ2Stage86
theorem cornerTriples_forall_stage153 :
    1 < (3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ 1 →
      ((((CornerTriplesLT ((3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ 1) ((2 / 3 : ℝ) ^ (6 + 2)) 0 ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ 1) ((2 / 3 : ℝ) ^ (6 + 2)) 0) ∧ (CornerTriplesLT ((3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ 1) ((2 / 3 : ℝ) ^ (6 + 2)) (-1 : ℝ) ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ 1) ((2 / 3 : ℝ) ^ (6 + 2)) (-1 : ℝ))) ∧ (0 < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (6 + 2)) ∧ 0 < 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (6 + 2)) ∧ 0 < 118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (6 + 2))))) ∧ (0 < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (6 + 2)) ∧ 0 < 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (6 + 2)) ∧ 0 < 118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (6 + 2))) ∧ ((3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ 1) * ((2 / 3 : ℝ) ^ (6 + 2)) = (1 / 2 : ℝ) ^ 1 ∧ ((3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ 1) * ((2 / 3 : ℝ) ^ (6 + 2)) < 1 ∧ ((3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ 1) * ((2 / 3 : ℝ) ^ (6 + 2)) ≤ 1 ∧ (118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (6 + 2)) < 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (6 + 2)) ∧ 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (6 + 2)) < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (6 + 2)) ∧ 118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (6 + 2)) < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (6 + 2))) :=
  fun h1 => cornerTriples_forall_stage149 6 1 (-1) (by norm_num) (by norm_num) h1 (by norm_num)

end BandJ2Stage153
