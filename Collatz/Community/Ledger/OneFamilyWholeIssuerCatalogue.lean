import Collatz.Community.Ledger.OneFamilyWholeIssuerRows00
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows01
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows02
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows03
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows04
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows05
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows06
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows07
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows08
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows09
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows10
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows11
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows12
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows13
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows14
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows15
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows16
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows17
import Collatz.Community.Ledger.OneFamilyWholeIssuerRows18

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

private theorem folded (gg : List (List PackedChunk)) :
    (gg.flatten.flatMap readChunk).all predicate = gg.all passGroup := by
  induction gg with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatten_cons,List.flatMap_append,List.all_append,List.all_cons,ih,
      passGroup,List.all_flatMap]
    rfl

private theorem cons_group {g : List PackedChunk} {gs : List (List PackedChunk)}
    (head : passGroup g=true) (tail : gs.all passGroup=true) :
    (g::gs).all passGroup=true := Bool.and_eq_true_iff.mpr ⟨head,tail⟩

private theorem groups : verifiedPackedGroups.all passGroup=true := by
  unfold verifiedPackedGroups
  refine cons_group rows00 ?_
  refine cons_group rows01 ?_
  refine cons_group rows02 ?_
  refine cons_group rows03 ?_
  refine cons_group rows04 ?_
  refine cons_group rows05 ?_
  refine cons_group rows06 ?_
  refine cons_group rows07 ?_
  refine cons_group rows08 ?_
  refine cons_group rows09 ?_
  refine cons_group rows10 ?_
  refine cons_group rows11 ?_
  refine cons_group rows12 ?_
  refine cons_group rows13 ?_
  refine cons_group rows14 ?_
  refine cons_group rows15 ?_
  refine cons_group rows16 ?_
  refine cons_group rows17 ?_
  refine cons_group rows18 ?_
  rfl

theorem catalogue : paperRequests.all predicate=true := by
  rw [original_numeric_rows,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel,(folded verifiedPackedGroups).trans groups⟩

theorem issued {f : RequestRay} (listed : hosts f all143=true) (j : ℕ)
    (sp : S (parent f j)) : drops (source f j) (Nat.size (source f j)) (source f j)=false :=
  retained catalogue listed j sp

#print axioms catalogue
#print axioms issued

end CollatzConjecture.OneFamilyOriginalIssuerSieve
