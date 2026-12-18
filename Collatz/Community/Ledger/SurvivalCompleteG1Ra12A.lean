import Mathlib
import Collatz.Community.Ledger.SurvivalKeys
import Collatz.Community.Ledger.SurvivalShardG1

/-! Survival completeness shard SurvivalCompleteG1Ra12A: g=1, ra 12..15
(lean-5c527b294b14). Every valid key canon tuple is in the
concatenated tuple-shard data; sg unchanged. -/

namespace SurvivalCompleteG1Ra12A

open SurvivalKeys

def data : List (List (ℕ × ℕ × ℕ) × List (Option ℤ)) :=
  SurvivalShardG1.data

set_option maxHeartbeats 6400000 in
theorem check_ra12 : completenessCheck (1) data 12 = true := by
  decide

set_option maxHeartbeats 6400000 in
theorem check_ra13 : completenessCheck (1) data 13 = true := by
  decide

end SurvivalCompleteG1Ra12A
