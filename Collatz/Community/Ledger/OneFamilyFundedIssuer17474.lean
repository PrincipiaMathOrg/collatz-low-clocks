import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer17474
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing17474 : Filing := ⟨3903535,2985984,75799136170,57982058496⟩

private def donor17473 : RequestRay := ⟨3903535,2985984,31228282,23887872⟩

private theorem member17473 : donor17473 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[0]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor17473 63 (by decide +kernel)

private def donor17475 : RequestRay := ⟨3903535,2985984,10117963306,7739670528⟩

private theorem member17475 : donor17475 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[1]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor17475 1 (by decide +kernel)

private def donor17476 : RequestRay := ⟨3903535,2985984,823402,629856⟩

private theorem member17476 : donor17476 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[1]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor17476 2 (by decide +kernel)

theorem paths17474 (j : ℕ) : Paths filing17474 j := by
  let B := buyer filing17474 j
  let N := issuer filing17474 j
  have up : 9*B-1=(682192225529+521838526464*j) := by dsimp[B,buyer,filing17474];omega

  have arm0_0 : Evidence B N (75799136170+57982058496*j) (281054537+214990848*j) := contact B N 75799136170 57982058496 16 281054537 214990848 j (by decide +kernel)

  have arm0_1 : Evidence B N (31228282+23887872*j) (281054537+214990848*j) := by
    have step := earlier filing17474 donor17473 j member17473 (by decide +kernel)
    have target : 9*parent donor17473 j-1=(281054537+214990848*j) := by dsimp[parent,donor17473];omega
    rw [target] at step
    exact step

  have arm0_2 : Evidence B N (31228282+23887872*j) (5855303+4478976*j) := contact B N 31228282 23887872 4 5855303 4478976 j (by decide +kernel)

  have arm0_3 : Evidence B N (3903535+2985984*j) (5855303+4478976*j) := contact B N 3903535 2985984 1 5855303 4478976 j (by decide +kernel)

  have arm1_0 : Evidence B N (682192225529+521838526464*j) (102444378473+78364164096*j) := contact B N 682192225529 521838526464 17 102444378473 78364164096 j (by decide +kernel)

  have arm1_1 : Evidence B N (91061669753+69657034752*j) (102444378473+78364164096*j) := contact B N 91061669753 69657034752 3 102444378473 78364164096 j (by decide +kernel)

  have arm1_2 : Evidence B N (10117963306+7739670528*j) (91061669753+69657034752*j) := by
    have step := earlier filing17474 donor17475 j member17475 (by decide +kernel)
    have target : 9*parent donor17475 j-1=(91061669753+69657034752*j) := by dsimp[parent,donor17475];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (10117963306+7739670528*j) (8336945+6377292*j) := contact B N 10117963306 7739670528 15 8336945 6377292 j (by decide +kernel)

  have arm1_4 : Evidence B N (7410617+5668704*j) (8336945+6377292*j) := contact B N 7410617 5668704 3 8336945 6377292 j (by decide +kernel)

  have arm1_5 : Evidence B N (823402+629856*j) (7410617+5668704*j) := by
    have step := earlier filing17474 donor17476 j member17476 (by decide +kernel)
    have target : 9*parent donor17476 j-1=(7410617+5668704*j) := by dsimp[parent,donor17476];omega
    rw [target] at step
    exact step

  have arm1_6 : Evidence B N (823402+629856*j) (308776+236196*j) := contact B N 823402 629856 3 308776 236196 j (by decide +kernel)

  have arm1_7 : Evidence B N (308776+236196*j) 1 := interval filing17474 308776 236196 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(((arm0_0.join arm0_1.flip).join arm0_2).join arm0_3.flip),(((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5.flip).join arm1_6).join arm1_7)⟩

def receipts17474 : List Receipt := [
  ⟨33250,10,0,22,9674221567,17179869184,(99287871535,176319369216)⟩,
  ⟨44987,12,0,25,11634679807,137438953472,(134334365743,1586874322944)⟩,
  ⟨458694,12,2,27,118625779711,137438953472,(3081727908971,3570467226624)⟩,
  ⟨128056,14,6,34,29437886463,1099511627776,(1451837940086,54226471004352)⟩,
  ⟨1533677,14,11,39,352562839551,1099511627776,(14671071599447,45753584909922)⟩,
  ⟨2501389,14,0,28,575021023231,1099511627776,(7469111435311,14281868906496)⟩,
  ⟨2902995,14,0,28,667342438399,1099511627776,(8668300525615,14281868906496)⟩,
  ⟨9503,16,0,31,1942093823,8796093022208,(28379709487,128536820158464)⟩,
  ⟨611912,16,0,31,125037314047,8796093022208,(1827163344943,128536820158464)⟩,
  ⟨15964834,16,1,32,3262227021823,8796093022208,(71506114185287,192805230237696)⟩,
  ⟨16567243,16,2,33,3385322242047,8796093022208,(111306434457707,289207845356544)⟩,
  ⟨28908120,16,0,31,5907035848703,8796093022208,(86319187693615,128536820158464)⟩,
  ⟨15362425,17,0,33,4185509068799,35184372088832,(45871959154735,385610460475392)⟩,
  ⟨39519198,17,0,33,10767047065599,35184372088832,(118003696824367,385610460475392)⟩,
  ⟨47195659,17,0,33,12858506870783,35184372088832,(140925486546991,385610460475392)⟩,
  ⟨62548581,17,1,34,17041426481151,35184372088832,(280153598988359,578415690713088)⟩,
  ⟨68417815,17,0,33,18640505405439,35184372088832,(204294504808495,385610460475392)⟩,
  ⟨97316432,17,0,33,26513963745279,35184372088832,(290585312792623,385610460475392)⟩,
  ⟨99123659,17,2,35,27006344626175,35184372088832,(665958743322731,867623536069632)⟩,
  ⟨332003680,19,0,36,80404221526015,281474976710656,(991357680324655,3470494144278528)⟩,
  ⟨421634148,19,0,36,102110812176383,281474976710656,(1258992823685167,3470494144278528)⟩,
  ⟨511264616,19,0,36,123817402826751,281474976710656,(1526627967045679,3470494144278528)⟩,
  ⟨690525552,19,0,36,167230584127487,281474976710656,(2061898253766703,3470494144278528)⟩,
  ⟨866851871,19,0,36,209933063684095,281474976710656,(2588405821079599,3470494144278528)⟩,
  ⟨956482339,19,0,36,231639654334463,281474976710656,(2856040964440111,3470494144278528)⟩]

theorem checked17474 : receipts17474.all (checked filing17474)=true := by decide +kernel

theorem original17474 (k : ℕ) (hit : ∃ c ∈ receipts17474, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing17474 k) (Nat.size (issuer filing17474 k)) (issuer filing17474 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing17474 k)) : Q P (buyer filing17474 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing17474 paths17474 c (List.all_eq_true.mp checked17474 c mem) k readout inv live below
#print axioms original17474

end CollatzConjecture.OneFamilyFundedIssuer17474
