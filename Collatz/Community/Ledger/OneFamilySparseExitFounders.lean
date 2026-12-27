import Collatz.Community.Ledger.TriplingPaperPackedTable
import Collatz.Community.Ledger.OneFamilySparseSourcePrice
namespace CollatzConjecture.OneFamilySparseExitFounders
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd TriplingPaperOccupancyCensus
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
private theorem contact {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {x y h k : ℕ} (eq : shortcutStep^[h] x=shortcutStep^[k] y) : P x ↔ P y := by
  have left:=label_iterate inv h x
  rw [eq] at left
  exact left.trans (label_iterate inv k y).symm
private def loan17457 : RequestRay := ⟨4665391,2985984,984106,629856⟩
private def block17457 := numericGroup17[0]'(by decide)
private theorem member17457 : loan17457 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block17457,List.mem_flatten.mpr ⟨numericGroup17,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]?=some numericGroup17 from rfl)
  · exact List.getElem_mem (n:=0) (by decide : 0<numericGroup17.length)
  · apply List.mem_of_getElem? (i:=47)
    decide +kernel
theorem founder121533635061514 (P : ℕ → Prop) (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 121533635061514) : Q P 121533635061514 := by
  have owned : S (parent loan17457 117484807) := sparse_of_request member17457 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have literal : parent loan17457 117484807=73998511581898 := by decide +kernel
  rw [literal] at owned
  have cheap : V 73998511581898 < V 121533635061514 := OneFamilySparseSourcePrice.strictly_earlier (by decide) (fun _ => owned)
  have smaller := below 73998511581898 (by decide) (by decide) cheap
  change P 73998511581898 ↔ P 665986604237081 at smaller
  change P 121533635061514 ↔ P 1093802715553625
  have port0 : P 121533635061514 ↔ P 73998511581898 := contact inv (h:=49) (k:=15) (by decide +kernel)
  have port1 : P 1093802715553625 ↔ P 665986604237081 := contact inv (h:=85) (k:=51) (by decide +kernel)
  exact port0.trans (smaller.trans port1.symm)
private def loan11052 : RequestRay := ⟨919791,497664,66225034,35831808⟩
private def block11052 := numericGroup10[12]'(by decide)
private theorem member11052 : loan11052 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block11052,List.mem_flatten.mpr ⟨numericGroup10,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=10) (show verifiedPackedGroups[10]?=some numericGroup10 from rfl)
  · exact List.getElem_mem (n:=12) (by decide : 12<numericGroup10.length)
  · apply List.mem_of_getElem? (i:=42)
    decide +kernel
theorem founder121533635061514Crossed (P : ℕ → Prop) (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 121533635061514) : Q P 121533635061514 := by
  have owned : S (parent loan11052 176823) := sparse_of_request member11052 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have literal : parent loan11052 176823=6335954011018 := by decide +kernel
  rw [literal] at owned
  have cheap : V 6335954011018 < V 121533635061514 := OneFamilySparseSourcePrice.strictly_earlier (by decide) (fun _ => owned)
  have smaller := below 6335954011018 (by decide) (by decide) cheap
  change P 6335954011018 ↔ P 57023586099161 at smaller
  change P 121533635061514 ↔ P 1093802715553625
  have port0 : P 1093802715553625 ↔ P 6335954011018 := contact inv (h:=95) (k:=21) (by decide +kernel)
  have port1 : P 121533635061514 ↔ P 57023586099161 := contact inv (h:=154) (k:=80) (by decide +kernel)
  exact port1.trans (smaller.symm.trans port0.symm)
private def loan0 : RequestRay := ⟨615,576,154,144⟩
private theorem member0 : loan0 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_left
  decide +kernel
theorem founder55618596640522 (P : ℕ → Prop) (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 55618596640522) : Q P 55618596640522 := by
  have owned : S (parent loan0 33070942066) := sparse_of_request member0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have literal : parent loan0 33070942066=4762215657658 := by decide +kernel
  rw [literal] at owned
  have cheap : V 4762215657658 < V 55618596640522 := OneFamilySparseSourcePrice.strictly_earlier (by decide) (fun _ => owned)
  have smaller := below 4762215657658 (by decide) (by decide) cheap
  change P 4762215657658 ↔ P 42859940918921 at smaller
  change P 55618596640522 ↔ P 500567369764697
  have port0 : P 55618596640522 ↔ P 4762215657658 := contact inv (h:=58) (k:=18) (by decide +kernel)
  have port1 : P 500567369764697 ↔ P 42859940918921 := contact inv (h:=197) (k:=157) (by decide +kernel)
  exact port0.trans (smaller.trans port1.symm)
private def loan150 : RequestRay := ⟨86319,82944,3107530,2985984⟩
private def block150 := numericGroup00[2]'(by decide)
private theorem member150 : loan150 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block150,List.mem_flatten.mpr ⟨numericGroup00,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=0) (show verifiedPackedGroups[0]?=some numericGroup00 from rfl)
  · exact List.getElem_mem (n:=2) (by decide : 2<numericGroup00.length)
  · apply List.mem_of_getElem? (i:=20)
    decide +kernel
theorem founder14278996748170 (P : ℕ → Prop) (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 14278996748170) : Q P 14278996748170 := by
  have owned : S (parent loan150 2872443) := sparse_of_request member150 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have literal : parent loan150 2872443=8577071946442 := by decide +kernel
  rw [literal] at owned
  have cheap : V 8577071946442 < V 14278996748170 := OneFamilySparseSourcePrice.strictly_earlier (by decide) (fun _ => owned)
  have smaller := below 8577071946442 (by decide) (by decide) cheap
  change P 8577071946442 ↔ P 77193647517977 at smaller
  change P 14278996748170 ↔ P 128510970733529
  have port0 : P 14278996748170 ↔ P 8577071946442 := contact inv (h:=40) (k:=25) (by decide +kernel)
  have port1 : P 128510970733529 ↔ P 77193647517977 := contact inv (h:=79) (k:=64) (by decide +kernel)
  exact port0.trans (smaller.trans port1.symm)
private def loan12421 : RequestRay := ⟨868863,497664,2316970,1327104⟩
private def block12421 := numericGroup12[2]'(by decide)
private theorem member12421 : loan12421 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block12421,List.mem_flatten.mpr ⟨numericGroup12,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]?=some numericGroup12 from rfl)
  · exact List.getElem_mem (n:=2) (by decide : 2<numericGroup12.length)
  · apply List.mem_of_getElem? (i:=3)
    decide +kernel
theorem founder72129660720202 (P : ℕ → Prop) (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 72129660720202) : Q P 72129660720202 := by
  have owned : S (parent loan12421 2326846) := sparse_of_request member12421 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have literal : parent loan12421 2326846=3087968950954 := by decide +kernel
  rw [literal] at owned
  have cheap : V 3087968950954 < V 72129660720202 := OneFamilySparseSourcePrice.strictly_earlier (by decide) (fun _ => owned)
  have smaller := below 3087968950954 (by decide) (by decide) cheap
  change P 3087968950954 ↔ P 27791720558585 at smaller
  change P 72129660720202 ↔ P 649166946481817
  have port0 : P 72129660720202 ↔ P 3087968950954 := contact inv (h:=66) (k:=25) (by decide +kernel)
  have port1 : P 649166946481817 ↔ P 27791720558585 := contact inv (h:=102) (k:=61) (by decide +kernel)
  exact port0.trans (smaller.trans port1.symm)
private def loan6726 : RequestRay := ⟨940159,497664,142625674,75497472⟩
private def block6726 := numericGroup06[9]'(by decide)
private theorem member6726 : loan6726 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block6726,List.mem_flatten.mpr ⟨numericGroup06,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=6) (show verifiedPackedGroups[6]?=some numericGroup06 from rfl)
  · exact List.getElem_mem (n:=9) (by decide : 9<numericGroup06.length)
  · apply List.mem_of_getElem? (i:=4)
    decide +kernel
theorem founder14867661289546 (P : ℕ → Prop) (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 14867661289546) : Q P 14867661289546 := by
  have owned : S (parent loan6726 22787) := sparse_of_request member6726 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have literal : parent loan6726 22787=1720503520138 := by decide +kernel
  rw [literal] at owned
  have cheap : V 1720503520138 < V 14867661289546 := OneFamilySparseSourcePrice.strictly_earlier (by decide) (fun _ => owned)
  have smaller := below 1720503520138 (by decide) (by decide) cheap
  change P 1720503520138 ↔ P 15484531681241 at smaller
  change P 14867661289546 ↔ P 133808951605913
  have port0 : P 14867661289546 ↔ P 1720503520138 := contact inv (h:=89) (k:=32) (by decide +kernel)
  have port1 : P 133808951605913 ↔ P 15484531681241 := contact inv (h:=125) (k:=68) (by decide +kernel)
  exact port0.trans (smaller.trans port1.symm)
private def loan4 : RequestRay := ⟨21735,13824,55018,34992⟩
private def block4 := numericGroup00[0]'(by decide)
private theorem member4 : loan4 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block4,List.mem_flatten.mpr ⟨numericGroup00,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=0) (show verifiedPackedGroups[0]?=some numericGroup00 from rfl)
  · exact List.getElem_mem (n:=0) (by decide : 0<numericGroup00.length)
  · apply List.mem_of_getElem? (i:=2)
    decide +kernel
theorem founder95155662590794 (P : ℕ → Prop) (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 95155662590794) : Q P 95155662590794 := by
  have owned : S (parent loan4 232838558) := sparse_of_request member4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have literal : parent loan4 232838558=8147486876554 := by decide +kernel
  rw [literal] at owned
  have cheap : V 8147486876554 < V 95155662590794 := OneFamilySparseSourcePrice.strictly_earlier (by decide) (fun _ => owned)
  have smaller := below 8147486876554 (by decide) (by decide) cheap
  change P 8147486876554 ↔ P 73327381888985 at smaller
  change P 95155662590794 ↔ P 856400963317145
  have port0 : P 95155662590794 ↔ P 8147486876554 := contact inv (h:=71) (k:=31) (by decide +kernel)
  have port1 : P 856400963317145 ↔ P 73327381888985 := contact inv (h:=106) (k:=66) (by decide +kernel)
  exact port0.trans (smaller.trans port1.symm)
#print axioms founder121533635061514
#print axioms founder121533635061514Crossed
#print axioms founder55618596640522
#print axioms founder14278996748170
#print axioms founder72129660720202
#print axioms founder14867661289546
#print axioms founder95155662590794
end CollatzConjecture.OneFamilySparseExitFounders
