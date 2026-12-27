import Collatz.Community.Ledger.OneFamilySparse7461OwnerAtEight
import Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparse7461UnboundedTransfer
open Function TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open TriplingPaperOccupancyCensus OneFamilySparseSourceTransport OneFamilySparse7461ThreeIssuers
open private row keeps iter move label from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

private def request : RequestRay := ⟨830463,497664,383109850,229582512⟩
private def pack := numericGroup11[11]'(by decide)
private theorem registered : request ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨pack, List.mem_flatten.mpr ⟨numericGroup11, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i:=11) (show verifiedPackedGroups[11]?=some numericGroup11 from rfl)
  · exact List.getElem_mem (n:=11) (by decide : 11<numericGroup11.length)
  · exact List.mem_of_getElem? (i:=5) (show (certifiedReader pack.count pack.start pack.bits)[5]?=some request by decide +kernel)

private theorem fl (n : ℕ) : n≤V n := by unfold V rank;split <;>omega
private theorem issued (j : ℕ) (live : S (2337351022210178158761322+5968995832459800663293952*j)) : S (1619501046778801886981050+4135790861975929705463808*j) := by
  have who : buyer (116510876314+297538935552*j)=(2337351022210178158761322+5968995832459800663293952*j) := by unfold buyer;ring
  have known := OneFamilySparse7461OwnerAtEight.retained (116510876314+297538935552*j) (455120610+1162261467*j) (by omega) (who.symm ▸ live)
  have val : OneFamilySparse7461OwnerAtEight.owner (116510876314+297538935552*j)=(15199966003297404070591+38816819923530685612032*j) := by unfold OneFamilySparse7461OwnerAtEight.owner;ring
  rw [val] at known
  have paid : parent request (7054113280103850+18014398509481984*j)=(1619501046778801886981050+4135790861975929705463808*j) := by dsimp [parent,request];omega
  have bank : source request (7054113280103850+18014398509481984*j)=(3510578231429603236863+8965117619822842085376*j) := by dsimp [source,request];omega
  rw [←paid]
  apply sparse_of_request registered (by decide) (by dsimp [parent,request];omega)
  rw [bank]
  have small : (3510578231429603236863+8965117619822842085376*j)≤(15199966003297404070591+38816819923530685612032*j) := by omega
  apply retained_of_contact (p:=36) (q:=8) small _ _ _ known
  · exact Nat.add_le_add (Nat.size_le_size small) (by decide)
  · exact keeps 3510578231429603236863 8965117619822842085376 36 j (by decide +kernel)
  · rw [iter,iter]
    exact (row 3510578231429603236863 8965117619822842085376 36 129852834567232119931190 331610879581100036849664 j (by decide +kernel) (by decide +kernel)).trans (row 15199966003297404070591 38816819923530685612032 8 129852834567232119931190 331610879581100036849664 j (by decide +kernel) (by decide +kernel)).symm

/-- The raw upper comparison uses the true earlier guard at every natural cofactor. -/
theorem upper (j : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
     (below : TriplingAgreementBelowWith V P (buyer (116510876314+297538935552*j))) : P (9*buyer (116510876314+297538935552*j)-1) ↔ P 1 := by
  have who : buyer (116510876314+297538935552*j)=(2337351022210178158761322+5968995832459800663293952*j) := by unfold buyer;ring
  rw [who] at below ⊢
  have prev := OneFamilySparseSourcePrice.comparison (show 0<(1619501046778801886981050+4135790861975929705463808*j) by omega)
    (show (1619501046778801886981050+4135790861975929705463808*j)%9=1 by omega) (show (1619501046778801886981050+4135790861975929705463808*j)<(2337351022210178158761322+5968995832459800663293952*j) by omega) (issued j) below
  change P (1619501046778801886981050+4135790861975929705463808*j) ↔ P (9*(1619501046778801886981050+4135790861975929705463808*j)-1) at prev
  rw [show 9*(1619501046778801886981050+4135790861975929705463808*j)-1=(14575509421009216982829449+37222117757783367349174272*j) by omega] at prev
  rw [show 9*(2337351022210178158761322+5968995832459800663293952*j)-1=(21036159199891603428851897+53720962492138205969645568*j) by omega]
  have gate := (row 21036159199891603428851897 53720962492138205969645568 30 93705297757076418549281 239299329230617529590083 j (by decide +kernel) (by decide +kernel)).trans (row 14575509421009216982829449 37222117757783367349174272 58 93705297757076418549281 239299329230617529590083 j (by decide +kernel) (by decide +kernel)).symm
  have endw := (row 1619501046778801886981050 4135790861975929705463808 51 7523116779288626944 19212113318015887488 j (by decide +kernel) (by decide +kernel))
  have one := interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    inv below (show 0<(7523116779288626944+19212113318015887488*j) by omega) ((show 196609*(7523116779288626944+19212113318015887488*j)≤(2337351022210178158761322+5968995832459800663293952*j) by omega).trans (fl _))
  exact (move inv gate).trans (prev.symm.trans
    ((label inv 51 _).trans ((Iff.of_eq (congrArg P endw)).trans one)))

/-- Both original endpoints are paid on this complete refinement, including unbounded units. -/
theorem original (j : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer (430539156556984426066375066+1654036963642028364526653696*j))) : Q P (buyer (430539156556984426066375066+1654036963642028364526653696*j)) := by
  have param : (116510876314+297538935552*(1447001064779101+5559060566555523*j))=(430539156556984426066375066+1654036963642028364526653696*j) := by ring
  have hi := upper (1447001064779101+5559060566555523*j) inv (param.symm ▸ below)
  rw [param] at hi
  have b : buyer (430539156556984426066375066+1654036963642028364526653696*j)=(8637143325231350256430539655516068058474+33182009354161535119373618073371878096896*j) := by unfold buyer;ring
  have lo := (row 8637143325231350256430539655516068058474 33182009354161535119373618073371878096896 16 96076621766565770522123159925403039775 369105298144283433563588982780274950144 j (by decide +kernel) (by decide +kernel)).trans (row 43249086383554371648115996301983743 166153499473114484112975882535043072 103 96076621766565770522123159925403039775 369105298144283433563588982780274950144 j (by decide +kernel) (by decide +kernel)).symm
  have one := interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    inv below (show 0<(43249086383554371648115996301983743+166153499473114484112975882535043072*j) by omega)
    ((show 196609*(43249086383554371648115996301983743+166153499473114484112975882535043072*j)≤buyer (430539156556984426066375066+1654036963642028364526653696*j) by rw [b];omega).trans (fl _))
  change P _ ↔ P (9*buyer (430539156556984426066375066+1654036963642028364526653696*j)-1)
  exact ((Iff.of_eq (congrArg P b)).trans ((move inv lo).trans one)).trans hi.symm
#print axioms upper
#print axioms original
end CollatzConjecture.OneFamilySparse7461UnboundedTransfer
