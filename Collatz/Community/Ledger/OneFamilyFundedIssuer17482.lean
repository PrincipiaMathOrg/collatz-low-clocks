import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer17482
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing17482 : Filing := ⟨5894191,2985984,114453841834,57982058496⟩

private def donor17481 : RequestRay := ⟨5894191,2985984,47153530,23887872⟩

private theorem member17481 : donor17481 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[1]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor17481 7 (by decide +kernel)

private def donor17483 : RequestRay := ⟨5894191,2985984,15277743658,7739670528⟩

private theorem member17483 : donor17483 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[1]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor17483 9 (by decide +kernel)

private def donor17484 : RequestRay := ⟨5894191,2985984,1243306,629856⟩

private theorem member17484 : donor17484 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[1]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor17484 10 (by decide +kernel)

theorem paths17482 (j : ℕ) : Paths filing17482 j := by
  let B := buyer filing17482 j
  let N := issuer filing17482 j
  have up : 9*B-1=(1030084576505+521838526464*j) := by dsimp[B,buyer,filing17482];omega

  have arm0_0 : Evidence B N (114453841834+57982058496*j) (424381769+214990848*j) := contact B N 114453841834 57982058496 16 424381769 214990848 j (by decide +kernel)

  have arm0_1 : Evidence B N (47153530+23887872*j) (424381769+214990848*j) := by
    have step := earlier filing17482 donor17481 j member17481 (by decide +kernel)
    have target : 9*parent donor17481 j-1=(424381769+214990848*j) := by dsimp[parent,donor17481];omega
    rw [target] at step
    exact step

  have arm0_2 : Evidence B N (47153530+23887872*j) (8841287+4478976*j) := contact B N 47153530 23887872 4 8841287 4478976 j (by decide +kernel)

  have arm0_3 : Evidence B N (5894191+2985984*j) (8841287+4478976*j) := contact B N 5894191 2985984 1 8841287 4478976 j (by decide +kernel)

  have arm1_0 : Evidence B N (1030084576505+521838526464*j) (154687154537+78364164096*j) := contact B N 1030084576505 521838526464 17 154687154537 78364164096 j (by decide +kernel)

  have arm1_1 : Evidence B N (137499692921+69657034752*j) (154687154537+78364164096*j) := contact B N 137499692921 69657034752 3 154687154537 78364164096 j (by decide +kernel)

  have arm1_2 : Evidence B N (15277743658+7739670528*j) (137499692921+69657034752*j) := by
    have step := earlier filing17482 donor17483 j member17483 (by decide +kernel)
    have target : 9*parent donor17483 j-1=(137499692921+69657034752*j) := by dsimp[parent,donor17483];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (15277743658+7739670528*j) (12588473+6377292*j) := contact B N 15277743658 7739670528 15 12588473 6377292 j (by decide +kernel)

  have arm1_4 : Evidence B N (11189753+5668704*j) (12588473+6377292*j) := contact B N 11189753 5668704 3 12588473 6377292 j (by decide +kernel)

  have arm1_5 : Evidence B N (1243306+629856*j) (11189753+5668704*j) := by
    have step := earlier filing17482 donor17484 j member17484 (by decide +kernel)
    have target : 9*parent donor17484 j-1=(11189753+5668704*j) := by dsimp[parent,donor17484];omega
    rw [target] at step
    exact step

  have arm1_6 : Evidence B N (1243306+629856*j) (466240+236196*j) := contact B N 1243306 629856 3 466240 236196 j (by decide +kernel)

  have arm1_7 : Evidence B N (466240+236196*j) 1 := interval filing17482 466240 236196 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(((arm0_0.join arm0_1.flip).join arm0_2).join arm0_3.flip),(((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5.flip).join arm1_6).join arm1_7)⟩

def receipts17482 : List Receipt := [
  ⟨1708,9,0,20,373128191,4294967296,(5105954863,58773123072)⟩,
  ⟨308690,12,0,25,79832571903,137438953472,(921749295151,1586874322944)⟩,
  ⟨2635257,14,0,28,605794828287,1099511627776,(7868841132079,14281868906496)⟩,
  ⟨3036863,14,0,28,698116243455,1099511627776,(9068030222383,14281868906496)⟩,
  ⟨4040878,14,1,29,928919781375,1099511627776,(18099004422215,21422803359744)⟩,
  ⟨4643287,14,2,30,1067401904127,1099511627776,(31195769813099,32134205039616)⟩,
  ⟨19275247,16,0,31,3938671263743,8796093022208,(57555585032239,128536820158464)⟩,
  ⟨21684883,16,6,37,4431052144639,8796093022208,(245850388382774,488038239039168)⟩,
  ⟨33423351,16,0,31,6829670531071,8796093022208,(99801597206575,128536820158464)⟩,
  ⟨34025760,16,0,31,6952765751295,8796093022208,(101600380842031,128536820158464)⟩,
  ⟨2794935,17,1,34,761483493375,35184372088832,(12518455627847,578415690713088)⟩,
  ⟨29886325,17,0,33,8142560952319,35184372088832,(89240094162991,385610460475392)⟩,
  ⟨37562786,17,0,33,10234020757503,35184372088832,(112161883885615,385610460475392)⟩,
  ⟨58784942,17,0,33,16016019292159,35184372088832,(175530902147119,385610460475392)⟩,
  ⟨68268630,17,6,39,18599859978239,35184372088832,(773989334290550,1464114717117504)⟩,
  ⟨89490786,17,2,35,24381858512895,35184372088832,(601240637334635,867623536069632)⟩,
  ⟨105971098,17,0,33,28871936704511,35184372088832,(316428008984623,385610460475392)⟩,
  ⟨108905715,17,0,33,29671476166655,35184372088832,(325190728392751,385610460475392)⟩,
  ⟨116582176,17,0,33,31762935971839,35184372088832,(348112518115375,385610460475392)⟩,
  ⟨64090481,19,0,36,15521350156287,281474976710656,(191373156712495,3470494144278528)⟩,
  ⟨243351417,19,0,36,58934531457023,281474976710656,(726643443433519,3470494144278528)⟩,
  ⟨422612353,19,0,36,102347712757759,281474976710656,(1261913730154543,3470494144278528)⟩,
  ⟨957460544,19,0,36,231876554915839,281474976710656,(2858961870909487,3470494144278528)⟩]

theorem checked17482 : receipts17482.all (checked filing17482)=true := by decide +kernel

theorem original17482 (k : ℕ) (hit : ∃ c ∈ receipts17482, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing17482 k) (Nat.size (issuer filing17482 k)) (issuer filing17482 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing17482 k)) : Q P (buyer filing17482 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing17482 paths17482 c (List.all_eq_true.mp checked17482 c mem) k readout inv live below
#print axioms original17482

end CollatzConjecture.OneFamilyFundedIssuer17482
