import Mathlib
import Collatz.Community.Ledger.SurvivalKeys
import Collatz.Community.Ledger.SurvivalShardG1

/-! Survival completeness shard SurvivalCompleteG1Ra4: g=1, ra 4..7
(lean-5c527b294b14). Every valid key canon tuple is in the
concatenated tuple-shard data; sg unchanged. -/

namespace SurvivalCompleteG1Ra4

open SurvivalKeys

def data : List (List (ℕ × ℕ × ℕ) × List (Option ℤ)) :=
  SurvivalShardG1.data

set_option maxHeartbeats 6400000 in
theorem check_ra4 : completenessCheck (1) data 4 = true := by
  decide

set_option maxHeartbeats 6400000 in
theorem check_ra5 : completenessCheck (1) data 5 = true := by
  decide

set_option maxHeartbeats 6400000 in
theorem check_ra6 : completenessCheck (1) data 6 = true := by
  decide

set_option maxHeartbeats 6400000 in
theorem check_ra7 : completenessCheck (1) data 7 = true := by
  decide

end SurvivalCompleteG1Ra4
