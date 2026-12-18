import Mathlib
import Collatz.Community.Ledger.CgCompleteFast
import Collatz.Community.Ledger.CgShardG1A
import Collatz.Community.Ledger.CgShardG1B
import Collatz.Community.Ledger.CgShardG1CtoF
import Collatz.Community.Ledger.CgShardG1GtoH

/-! c_g fast completeness G1 ra 11..12 (lean-5307cbdbf72e stage 3).
fastCheckRa decide shards (6 reps/key); cg unchanged; other ra/g not claimed. -/

namespace CgCompleteFastG1Ra11to12

open CgCompleteCommon

def distinctData :
    List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ)) :=
  CgShardG1A.data ++ CgShardG1B.data ++ CgShardG1C.data ++ CgShardG1D.data ++ CgShardG1E.data ++ CgShardG1F.data ++ CgShardG1G.data ++ CgShardG1H.data

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 100000 in
theorem complete_ra11 : CgCompleteFast.fastCheckRa 1 distinctData 11 = true := by
  decide

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 100000 in
theorem complete_ra12 : CgCompleteFast.fastCheckRa 1 distinctData 12 = true := by
  decide

end CgCompleteFastG1Ra11to12
