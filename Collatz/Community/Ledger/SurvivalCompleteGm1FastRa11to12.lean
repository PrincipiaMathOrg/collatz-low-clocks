import Mathlib
import Collatz.Community.Ledger.SurvivalKeys
import Collatz.Community.Ledger.SurvivalCompleteGm1Fast

/-! Bucketed fast completeness g=-1 ra 9..12 (lean-c,
lean-5c527b294b14): fastCheck decide in take-2 buckets, generic lemma
gives completenessCheck unchanged. sg unchanged. Supports tau/gamma
route only, Collatz not proved. -/

namespace SurvivalCompleteGm1FastRa11to12

open SurvivalKeys SurvivalCompleteFast

set_option maxHeartbeats 6400000 in set_option maxRecDepth 16384 in
theorem check_ra11 : completenessCheck (-1) SurvivalCompleteGm1Fast.dataGm1 11 = true :=
  completenessCheck_of_fastCheck SurvivalCompleteGm1Fast.selectGm1_subset (by decide)
set_option maxHeartbeats 6400000 in set_option maxRecDepth 16384 in
theorem check_ra12 : completenessCheck (-1) SurvivalCompleteGm1Fast.dataGm1 12 = true :=
  completenessCheck_of_fastCheck SurvivalCompleteGm1Fast.selectGm1_subset (by decide)

end SurvivalCompleteGm1FastRa11to12
