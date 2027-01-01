import Mathlib
import Collatz.Community.Ledger.CgCompleteFast
import Collatz.Community.Ledger.CgShardG0AtoD
import Collatz.Community.Ledger.CgShardG0EtoH
import Collatz.Community.Ledger.CgShardG0ItoJ

/-! c_g fast completeness G0 ra 6 (lean-5307cbdbf72e stage 3; split from Ra6to7 after runner OOM kill on the 2ra file cfaf51fa).
fastCheckRa decide shard (6 reps/key); cg unchanged; other ra/g not claimed. -/

namespace CgCompleteFastG0Ra6

open CgCompleteCommon

def distinctData :
    List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ)) :=
  CgShardG0A.data ++ CgShardG0B.data ++ CgShardG0C.data ++ CgShardG0D.data ++ CgShardG0E.data ++ CgShardG0F.data ++ CgShardG0G.data ++ CgShardG0H.data ++ CgShardG0I.data ++ CgShardG0J.data

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 100000 in
theorem complete_ra6 : CgCompleteFast.fastCheckRa 0 distinctData 6 = true := by
  decide

end CgCompleteFastG0Ra6
