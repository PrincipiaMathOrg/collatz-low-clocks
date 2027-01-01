import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12394
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12394 : Filing := ⟨882687,497664,9641303434,5435817984⟩

private def donor12395 : RequestRay := ⟨882687,497664,4067425162,2293235712⟩

private theorem member12395 : donor12395 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[1]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor12395 41 (by decide +kernel)

private def donor12396 : RequestRay := ⟨882687,497664,2353834,1327104⟩

private theorem member12396 : donor12396 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[1]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor12396 42 (by decide +kernel)

theorem paths12394 (j : ℕ) : Paths filing12394 j := by
  let B := buyer filing12394 j
  let N := issuer filing12394 j
  have up : 9*B-1=(86771730905+48922361856*j) := by dsimp[B,buyer,filing12394];omega

  have arm0_0 : Evidence B N (9641303434+5435817984*j) (2979071+1679616*j) := contact B N 9641303434 5435817984 18 2979071 1679616 j (by decide +kernel)

  have arm0_1 : Evidence B N (882687+497664*j) (2979071+1679616*j) := contact B N 882687 497664 3 2979071 1679616 j (by decide +kernel)

  have arm1_0 : Evidence B N (86771730905+48922361856*j) (25450112+14348907*j) := contact B N 86771730905 48922361856 26 25450112 14348907 j (by decide +kernel)

  have arm1_1 : Evidence B N (36606826457+20639121408*j) (25450112+14348907*j) := contact B N 36606826457 20639121408 20 25450112 14348907 j (by decide +kernel)

  have arm1_2 : Evidence B N (4067425162+2293235712*j) (36606826457+20639121408*j) := by
    have step := earlier filing12394 donor12395 j member12395 (by decide +kernel)
    have target : 9*parent donor12395 j-1=(36606826457+20639121408*j) := by dsimp[parent,donor12395];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (4067425162+2293235712*j) (35748854+20155392*j) := contact B N 4067425162 2293235712 10 35748854 20155392 j (by decide +kernel)

  have arm1_4 : Evidence B N (21184505+11943936*j) (35748854+20155392*j) := contact B N 21184505 11943936 4 35748854 20155392 j (by decide +kernel)

  have arm1_5 : Evidence B N (2353834+1327104*j) (21184505+11943936*j) := by
    have step := earlier filing12394 donor12396 j member12396 (by decide +kernel)
    have target : 9*parent donor12396 j-1=(21184505+11943936*j) := by dsimp[parent,donor12396];omega
    rw [target] at step
    exact step

  have arm1_6 : Evidence B N (2353834+1327104*j) (27584+15552*j) := contact B N 2353834 1327104 8 27584 15552 j (by decide +kernel)

  have arm1_7 : Evidence B N (27584+15552*j) 1 := interval filing12394 27584 15552 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),(((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5.flip).join arm1_6).join arm1_7)⟩

def receipts12394 : List Receipt := [
  ⟨8963,9,1,19,244521983,536870912,(6692167679,14693280768)⟩,
  ⟨752398,13,1,25,16215195647,34359738368,(561663421439,1190155742208)⟩,
  ⟨7141791,15,1,28,136813281279,274877906944,(5331319738367,10711401679872)⟩,
  ⟨10354639,15,1,28,198360891391,274877906944,(7729697918975,10711401679872)⟩,
  ⟨29522818,16,2,31,754080284671,1099511627776,(33058000304639,48201307559424)⟩,
  ⟨33429969,16,1,30,853877850111,1099511627776,(24955339462655,32134205039616)⟩,
  ⟨11157851,18,1,33,253330718719,8796093022208,(8329292464127,289207845356544)⟩,
  ⟨109592170,18,1,33,2488208457727,8796093022208,(81810117860351,289207845356544)⟩,
  ⟨150229255,18,1,33,3410843140095,8796093022208,(112145539264511,289207845356544)⟩,
  ⟨225186638,18,1,33,5112694571007,8796093022208,(168100925844479,289207845356544)⟩,
  ⟨254085255,20,1,36,5127836532735,70368744177664,(189673627840511,2602870608208896)⟩,
  ⟨2109913530,20,2,37,42581343862783,70368744177664,(2362563017722367,3904305912313344)⟩,
  ⟨2156867402,20,1,36,43528946188287,70368744177664,(1610092889447423,2602870608208896)⟩,
  ⟨2630088636,20,4,39,53079288315903,70368744177664,(6626308436134271,8784688302705024)⟩,
  ⟨2948868529,20,1,36,59512763449343,70368744177664,(2201318562748415,2602870608208896)⟩,
  ⟨791868063,21,1,38,21308175810559,281474976710656,(591126342881279,7808611824626688)⟩,
  ⟨1063694084,21,1,38,28622672887807,281474976710656,(794043380253695,7808611824626688)⟩,
  ⟨1879172147,21,1,38,50566164119551,281474976710656,(1402794492370943,7808611824626688)⟩,
  ⟨3203086848,21,1,38,86191047180287,281474976710656,(2391091521008639,7808611824626688)⟩,
  ⟨5614305633,21,1,38,151073918550015,281474976710656,(4191056699135999,7808611824626688)⟩,
  ⟨6684002015,21,1,38,179858105696255,281474976710656,(4989580769513471,7808611824626688)⟩,
  ⟨68385228702,23,1,41,1635698381684735,2251799813685248,(51049299686452223,70277506421640192)⟩,
  ⟨92532631956,23,1,41,2213277329260543,2251799813685248,(69075239625950207,70277506421640192)⟩]

theorem checked12394 : receipts12394.all (checked filing12394)=true := by decide +kernel

theorem original12394 (k : ℕ) (hit : ∃ c ∈ receipts12394, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12394 k) (Nat.size (issuer filing12394 k)) (issuer filing12394 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12394 k)) : Q P (buyer filing12394 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12394 paths12394 c (List.all_eq_true.mp checked12394 c mem) k readout inv live below
#print axioms original12394

end CollatzConjecture.OneFamilyFundedIssuer12394
