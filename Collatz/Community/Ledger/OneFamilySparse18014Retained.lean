import Collatz.Community.Ledger.OneFamilySparseEarlierReturn
import Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
namespace CollatzConjecture.OneFamilySparse18014Retained
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd TriplingPaperOccupancyCensus
open private row move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
set_option maxRecDepth 150000
set_option maxHeartbeats 2000000
private def loan18015 : RequestRay := ⟨18947067,17915904,1277484634,1207959552⟩
private def bl18015 := numericGroup17[9]'(by decide)
private theorem mem18015 : loan18015∈paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨bl18015,List.mem_flatten.mpr ⟨numericGroup17,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]?=some numericGroup17 from rfl)
  · exact List.getElem_mem (n:=9) (by decide : 9<numericGroup17.length)
  · apply List.mem_of_getElem? (i:=29)
    decide +kernel

/-- One authentic sibling with the same retained issuer supplies both original comparisons. -/
theorem original_of_owner (j : ℕ) {P : ℕ→Prop} (inv : ∀ q, P q ↔ P (shortcutStep q))
    (owner : S (2068406752923029386+4924686192529637376*j) → drops (126245529353211+300578991243264*j) (Nat.size (126245529353211+300578991243264*j)) (126245529353211+300578991243264*j)=false)
    (below : TriplingAgreementBelowWith V P (2068406752923029386+4924686192529637376*j)) : Q P (2068406752923029386+4924686192529637376*j) := by
  have sourceOk : source loan18015 (7046561+16777216*j)=(126245529353211+300578991243264*j) := by unfold source loan18015;dsimp <;> ring
  have donorOk : parent loan18015 (7046561+16777216*j)=(8511961946185306+20266198323167232*j) := by unfold parent loan18015;dsimp <;> ring
  have price := OneFamilySparseSourcePrice.comparison (d:=(8511961946185306+20266198323167232*j)) (by omega) (by omega)
    (show (8511961946185306+20266198323167232*j)<(2068406752923029386+4924686192529637376*j) by omega) (fun live=>by
      rw [←donorOk]
      apply sparse_of_request mem18015 (by decide)
      · rw [donorOk];omega
      · simpa only [sourceOk] using owner live) below
  change P (8511961946185306+20266198323167232*j) ↔ P (9*(8511961946185306+20266198323167232*j)-1) at price
  rw [show 9*(8511961946185306+20266198323167232*j)-1=(76607657515667753+182395784908505088*j) by omega] at price
  change P (2068406752923029386+4924686192529637376*j) ↔ P (9*(2068406752923029386+4924686192529637376*j)-1)
  rw [show 9*(2068406752923029386+4924686192529637376*j)-1=(18615660776307264473+44322175732766736384*j) by omega]
  exact (move inv ((row 2068406752923029386 4924686192529637376 51 259427661789431 617673396283947 j (by decide +kernel) (by decide +kernel)).trans (row 8511961946185306 20266198323167232 51 259427661789431 617673396283947 j (by decide +kernel) (by decide +kernel)).symm)).trans
    (price.trans (move inv ((row 76607657515667753 182395784908505088 12 122710654531322300 292162779488452608 j (by decide +kernel) (by decide +kernel)).trans (row 18615660776307264473 44322175732766736384 12 122710654531322300 292162779488452608 j (by decide +kernel) (by decide +kernel)).symm)))
#print axioms original_of_owner
end CollatzConjecture.OneFamilySparse18014Retained
