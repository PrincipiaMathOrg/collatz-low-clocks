import Collatz.Community.Ledger.OneFamilyTwoDyadicRows00
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows01
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows02
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows03
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows04
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows05
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows06
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows07
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows08
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows09
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows10
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows11
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows12
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows13
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows14
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows15
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows16
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows17
import Collatz.Community.Ledger.OneFamilyTwoDyadicRows18

namespace CollatzConjecture.OneFamilyTwoDyadicRows
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilyOriginalIssuerSieve OneFamilySparseIssuerLabels
open OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem folded (gg : List (List PackedChunk)) :
    (gg.flatten.flatMap decoded).all accepted = gg.all groupOK := by
  induction gg with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatten_cons,List.flatMap_append,List.all_append,List.all_cons,ih,
      groupOK,List.all_flatMap]
    rfl
private theorem cons_group {g : List PackedChunk} {gs : List (List PackedChunk)}
    (h : groupOK g=true) (t : gs.all groupOK=true) :
    (g::gs).all groupOK=true := Bool.and_eq_true_iff.mpr ⟨h,t⟩
private theorem groups : verifiedPackedGroups.all groupOK=true := by
  unfold verifiedPackedGroups
  refine cons_group group00 ?_
  refine cons_group group01 ?_
  refine cons_group group02 ?_
  refine cons_group group03 ?_
  refine cons_group group04 ?_
  refine cons_group group05 ?_
  refine cons_group group06 ?_
  refine cons_group group07 ?_
  refine cons_group group08 ?_
  refine cons_group group09 ?_
  refine cons_group group10 ?_
  refine cons_group group11 ?_
  refine cons_group group12 ?_
  refine cons_group group13 ?_
  refine cons_group group14 ?_
  refine cons_group group15 ?_
  refine cons_group group16 ?_
  refine cons_group group17 ?_
  refine cons_group group18 ?_
  rfl
theorem catalogue : paperRequests.all accepted=true := by
  rw [original_numeric_rows,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel,(folded verifiedPackedGroups).trans groups⟩

end CollatzConjecture.OneFamilyTwoDyadicRows
