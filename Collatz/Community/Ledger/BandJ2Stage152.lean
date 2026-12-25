import Mathlib
import Collatz.Community.Ledger.BandJ2Stage151
import Collatz.Community.Ledger.BandJ2Stage149
import Collatz.Community.Ledger.BandJ2Stage86

/-! Stage152 lean-282e40ac071f DO NOT SUBMIT until stage151 verdict:
forall full corner package, a=1 specialization of stage149. Instantiation bridge only;
gap_other assembly over all pairs/i, concrete CDEA predicate
identification, persistence, gamma, StepOnS NOT established. -/
namespace BandJ2Stage152

open BandJ2Stage149 BandJ2Stage86
theorem cornerTriples_forall_stage152 :
    ∀ (m : ℕ) (c : ℝ), 6 ≤ m →
      1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ 1 → c < 0 →
      ((((CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ 1) ((2 / 3 : ℝ) ^ (m + 2)) 0 ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ 1) ((2 / 3 : ℝ) ^ (m + 2)) 0) ∧ (CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ 1) ((2 / 3 : ℝ) ^ (m + 2)) c ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ 1) ((2 / 3 : ℝ) ^ (m + 2)) c)) ∧ (0 < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 0 < 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 0 < 118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (m + 2))))) ∧ (0 < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 0 < 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 0 < 118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (m + 2))) ∧ ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ 1) * ((2 / 3 : ℝ) ^ (m + 2)) = (1 / 2 : ℝ) ^ 1 ∧ ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ 1) * ((2 / 3 : ℝ) ^ (m + 2)) < 1 ∧ ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ 1) * ((2 / 3 : ℝ) ^ (m + 2)) ≤ 1 ∧ (118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (m + 2)) < 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (m + 2)) < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (m + 2)) < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (m + 2))) :=
  fun m c hm h1 hc => cornerTriples_forall_stage149 m 1 c hm (by norm_num) h1 hc

end BandJ2Stage152
