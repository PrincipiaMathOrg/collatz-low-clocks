import Mathlib
import Collatz.Community.Ledger.BandJ2Stage150
import Collatz.Community.Ledger.BandJ2Stage149
import Collatz.Community.Ledger.BandJ2Stage86

/-! Stage151 lean-282e40ac071f DO NOT SUBMIT until stage150 verdict:
forall full corner package, m=6 specialization of stage149. Instantiation bridge only;
gap_other assembly over all pairs/i, concrete CDEA predicate
identification, persistence, gamma, StepOnS NOT established. -/
namespace BandJ2Stage151

open BandJ2Stage149 BandJ2Stage86
theorem cornerTriples_forall_stage151 :
    ∀ (a : ℕ) (c : ℝ), 1 ≤ a →
      1 < (3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ a → c < 0 →
      ((((CornerTriplesLT ((3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (6 + 2)) 0 ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (6 + 2)) 0) ∧ (CornerTriplesLT ((3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (6 + 2)) c ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (6 + 2)) c)) ∧ (0 < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (6 + 2)) ∧ 0 < 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (6 + 2)) ∧ 0 < 118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (6 + 2))))) ∧ (0 < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (6 + 2)) ∧ 0 < 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (6 + 2)) ∧ 0 < 118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (6 + 2))) ∧ ((3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (6 + 2)) = (1 / 2 : ℝ) ^ a ∧ ((3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (6 + 2)) < 1 ∧ ((3 / 2 : ℝ) ^ (6 + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (6 + 2)) ≤ 1 ∧ (118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (6 + 2)) < 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (6 + 2)) ∧ 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (6 + 2)) < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (6 + 2)) ∧ 118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (6 + 2)) < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (6 + 2))) :=
  fun a c ha h1 hc => cornerTriples_forall_stage149 6 a c (by norm_num) ha h1 hc

end BandJ2Stage151
