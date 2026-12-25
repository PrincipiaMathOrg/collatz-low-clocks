import Mathlib
import Collatz.Community.Ledger.SurvivalKeys
import Collatz.Community.Ledger.SurvivalCompleteFast

/-! Bucketed fast completeness g=0 ra 9..12 (lean-c,
lean-5c527b294b14): fastCheck decide in take-2 buckets, generic lemma
gives completenessCheck unchanged. sg unchanged. Supports tau/gamma
route only, Collatz not proved. -/

namespace SurvivalCompleteG0FastRa11to12

open SurvivalKeys SurvivalCompleteFast

set_option maxHeartbeats 6400000 in set_option maxRecDepth 16384 in
theorem check_ra11 : completenessCheck (0) SurvivalCompleteFast.dataG0 11 = true :=
  completenessCheck_of_fastCheck SurvivalCompleteFast.selectG0_subset (by decide)
set_option maxHeartbeats 6400000 in set_option maxRecDepth 16384 in
theorem check_ra12 : completenessCheck (0) SurvivalCompleteFast.dataG0 12 = true :=
  completenessCheck_of_fastCheck SurvivalCompleteFast.selectG0_subset (by decide)

end SurvivalCompleteG0FastRa11to12
