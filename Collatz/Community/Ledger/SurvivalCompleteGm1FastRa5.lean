import Mathlib
import Collatz.Community.Ledger.SurvivalKeys
import Collatz.Community.Ledger.SurvivalCompleteGm1Fast

/-! Bucketed fast completeness g=-1 ra 5 (split from Ra5to6 after exit137 OOM c3fe2a2e) (lean-c,
lean-5c527b294b14): fastCheck decide in take-2 buckets, generic lemma
gives completenessCheck unchanged. sg unchanged. Supports tau/gamma
route only, Collatz not proved. -/

namespace SurvivalCompleteGm1FastRa5

open SurvivalKeys SurvivalCompleteFast

set_option maxHeartbeats 6400000 in set_option maxRecDepth 16384 in
theorem check_ra5 : completenessCheck (-1) SurvivalCompleteGm1Fast.dataGm1 5 = true :=
  completenessCheck_of_fastCheck SurvivalCompleteGm1Fast.selectGm1_subset (by decide)

end SurvivalCompleteGm1FastRa5
