import Mathlib
import Collatz.Community.Ledger.SurvivalKeys
import Collatz.Community.Ledger.SurvivalShardG1

/-! Survival completeness shard SurvivalCompleteG1Ra12B: g=1, ra 14..15
(lean-5c527b294b14). Every valid key canon tuple is in the
concatenated tuple-shard data; sg unchanged. -/

namespace SurvivalCompleteG1Ra12B

open SurvivalKeys

def data : List (List (ℕ × ℕ × ℕ) × List (Option ℤ)) :=
  SurvivalShardG1.data

set_option maxHeartbeats 6400000 in
theorem check_ra14 : completenessCheck (1) data 14 = true := by
  decide

set_option maxHeartbeats 6400000 in
theorem check_ra15 : completenessCheck (1) data 15 = true := by
  decide

end SurvivalCompleteG1Ra12B
