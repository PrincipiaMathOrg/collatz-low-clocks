import Mathlib
import Collatz.Community.Ledger.CgCompleteFast
import Collatz.Community.Ledger.CgShardGm2AtoD
import Collatz.Community.Ledger.CgShardGm2EtoH
import Collatz.Community.Ledger.CgShardGm2ItoJ

/-! c_g fast completeness Gm2 ra 12..13 (lean-5307cbdbf72e stage 3).
fastCheckRa decide shards (6 reps/key); cg unchanged; other ra/g not claimed. -/

namespace CgCompleteFastGm2Ra12to13

open CgCompleteCommon

def distinctData :
    List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ)) :=
  CgShardGm2A.data ++ CgShardGm2B.data ++ CgShardGm2C.data ++ CgShardGm2D.data ++ CgShardGm2E.data ++ CgShardGm2F.data ++ CgShardGm2G.data ++ CgShardGm2H.data ++ CgShardGm2I.data ++ CgShardGm2J.data

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 100000 in
theorem complete_ra12 : CgCompleteFast.fastCheckRa (-2) distinctData 12 = true := by
  decide

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 100000 in
theorem complete_ra13 : CgCompleteFast.fastCheckRa (-2) distinctData 13 = true := by
  decide

end CgCompleteFastGm2Ra12to13
