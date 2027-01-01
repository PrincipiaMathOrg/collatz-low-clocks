import Mathlib
import Collatz.Community.Ledger.SurvivalKeys
import Collatz.Community.Ledger.SurvivalShardG1

/-! Survival completeness shard SurvivalCompleteG1Ra8: g=1, ra 8..11
(lean-5c527b294b14). Every valid key canon tuple is in the
concatenated tuple-shard data; sg unchanged. -/

namespace SurvivalCompleteG1Ra8

open SurvivalKeys

def data : List (List (ℕ × ℕ × ℕ) × List (Option ℤ)) :=
  SurvivalShardG1.data

set_option maxHeartbeats 6400000 in
theorem check_ra8 : completenessCheck (1) data 8 = true := by
  decide

set_option maxHeartbeats 6400000 in
theorem check_ra9 : completenessCheck (1) data 9 = true := by
  decide

set_option maxHeartbeats 6400000 in
theorem check_ra10 : completenessCheck (1) data 10 = true := by
  decide

set_option maxHeartbeats 6400000 in
theorem check_ra11 : completenessCheck (1) data 11 = true := by
  decide

end SurvivalCompleteG1Ra8
