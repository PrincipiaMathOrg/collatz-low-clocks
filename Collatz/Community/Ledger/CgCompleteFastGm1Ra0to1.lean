import Mathlib
import Collatz.Community.Ledger.CgCompleteFast
import Collatz.Community.Ledger.CgShardGm1AtoD
import Collatz.Community.Ledger.CgShardGm1EtoH
import Collatz.Community.Ledger.CgShardGm1ItoJ

/-! c_g fast completeness Gm1 ra 0..1 (lean-5307cbdbf72e stage 3).
fastCheckRa decide shards (6 reps/key); cg unchanged; other ra/g not claimed. -/

namespace CgCompleteFastGm1Ra0to1

open CgCompleteCommon

def distinctData :
    List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ)) :=
  CgShardGm1A.data ++ CgShardGm1B.data ++ CgShardGm1C.data ++ CgShardGm1D.data ++ CgShardGm1E.data ++ CgShardGm1F.data ++ CgShardGm1G.data ++ CgShardGm1H.data ++ CgShardGm1I.data ++ CgShardGm1J.data

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 100000 in
theorem complete_ra0 : CgCompleteFast.fastCheckRa (-1) distinctData 0 = true := by
  decide

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 100000 in
theorem complete_ra1 : CgCompleteFast.fastCheckRa (-1) distinctData 1 = true := by
  decide

end CgCompleteFastGm1Ra0to1
