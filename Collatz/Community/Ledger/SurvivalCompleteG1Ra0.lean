import Mathlib
import Collatz.Community.Ledger.SurvivalKeys
import Collatz.Community.Ledger.SurvivalShardG1

/-! Survival completeness shard SurvivalCompleteG1Ra0: g=1, ra 0..3
(lean-5c527b294b14). Every valid key canon tuple is in the
concatenated tuple-shard data; sg unchanged. -/

namespace SurvivalCompleteG1Ra0

open SurvivalKeys

def data : List (List (ℕ × ℕ × ℕ) × List (Option ℤ)) :=
  SurvivalShardG1.data

set_option maxHeartbeats 6400000 in
theorem check_ra0 : completenessCheck (1) data 0 = true := by
  decide

set_option maxHeartbeats 6400000 in
theorem check_ra1 : completenessCheck (1) data 1 = true := by
  decide

set_option maxHeartbeats 6400000 in
theorem check_ra2 : completenessCheck (1) data 2 = true := by
  decide

set_option maxHeartbeats 6400000 in
theorem check_ra3 : completenessCheck (1) data 3 = true := by
  decide

end SurvivalCompleteG1Ra0
