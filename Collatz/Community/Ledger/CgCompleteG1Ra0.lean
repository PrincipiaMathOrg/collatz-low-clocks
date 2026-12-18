import Mathlib
import Collatz.Community.Ledger.CgCompleteCommon
import Collatz.Community.Ledger.CgShardG1A
import Collatz.Community.Ledger.CgShardG1B
import Collatz.Community.Ledger.CgShardG1CtoF
import Collatz.Community.Ledger.CgShardG1GtoH

/-! c_g completeness g=1 ra=0 probe shard (lean-5307cbdbf72e stage 3).
Every realizable L=4 key tuple at g=1, ra=0 is in the concatenated
distinct-tuple data (or tot-empty exempt), via completeCheckRa decide.
cg constants unchanged; completeness for other ra/g not claimed here. -/

namespace CgCompleteG1Ra0

open CgCompleteCommon

def distinctData :
    List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ)) :=
  CgShardG1A.data ++ CgShardG1B.data ++ CgShardG1C.data ++ CgShardG1D.data ++ CgShardG1E.data ++ CgShardG1F.data ++ CgShardG1G.data ++ CgShardG1H.data

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 100000 in
theorem complete_ra0 : completeCheckRa 1 distinctData 0 = true := by
  decide

end CgCompleteG1Ra0
