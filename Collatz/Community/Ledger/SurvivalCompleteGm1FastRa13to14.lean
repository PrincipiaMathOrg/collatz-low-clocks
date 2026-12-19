import Mathlib
import Collatz.Community.Ledger.SurvivalKeys
import Collatz.Community.Ledger.SurvivalCompleteGm1Fast

/-! Bucketed fast completeness g=-1 ra 13..15 (lean-c,
lean-5c527b294b14): fastCheck decide in take-2 buckets, generic lemma
gives completenessCheck unchanged. sg unchanged. Supports tau/gamma
route only, Collatz not proved. -/

namespace SurvivalCompleteGm1FastRa13to14

open SurvivalKeys SurvivalCompleteFast

set_option maxHeartbeats 6400000 in set_option maxRecDepth 16384 in
theorem check_ra13 : completenessCheck (-1) SurvivalCompleteGm1Fast.dataGm1 13 = true :=
  completenessCheck_of_fastCheck SurvivalCompleteGm1Fast.selectGm1_subset (by decide)
set_option maxHeartbeats 6400000 in set_option maxRecDepth 16384 in
theorem check_ra14 : completenessCheck (-1) SurvivalCompleteGm1Fast.dataGm1 14 = true :=
  completenessCheck_of_fastCheck SurvivalCompleteGm1Fast.selectGm1_subset (by decide)

end SurvivalCompleteGm1FastRa13to14
