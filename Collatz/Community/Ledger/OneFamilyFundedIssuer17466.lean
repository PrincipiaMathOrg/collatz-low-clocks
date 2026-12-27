import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer17466
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing17466 : Filing := ⟨4401199,2985984,85462812586,57982058496⟩

private def donor17465 : RequestRay := ⟨4401199,2985984,35209594,23887872⟩

private theorem member17465 : donor17465 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[0]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor17465 55 (by decide +kernel)

private def donor17467 : RequestRay := ⟨4401199,2985984,11407908394,7739670528⟩

private theorem member17467 : donor17467 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[0]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor17467 57 (by decide +kernel)

private def donor17468 : RequestRay := ⟨4401199,2985984,928378,629856⟩

private theorem member17468 : donor17468 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[0]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor17468 58 (by decide +kernel)

theorem paths17466 (j : ℕ) : Paths filing17466 j := by
  let B := buyer filing17466 j
  let N := issuer filing17466 j
  have up : 9*B-1=(769165313273+521838526464*j) := by dsimp[B,buyer,filing17466];omega

  have arm0_0 : Evidence B N (85462812586+57982058496*j) (316886345+214990848*j) := contact B N 85462812586 57982058496 16 316886345 214990848 j (by decide +kernel)

  have arm0_1 : Evidence B N (35209594+23887872*j) (316886345+214990848*j) := by
    have step := earlier filing17466 donor17465 j member17465 (by decide +kernel)
    have target : 9*parent donor17465 j-1=(316886345+214990848*j) := by dsimp[parent,donor17465];omega
    rw [target] at step
    exact step

  have arm0_2 : Evidence B N (35209594+23887872*j) (6601799+4478976*j) := contact B N 35209594 23887872 4 6601799 4478976 j (by decide +kernel)

  have arm0_3 : Evidence B N (4401199+2985984*j) (6601799+4478976*j) := contact B N 4401199 2985984 1 6601799 4478976 j (by decide +kernel)

  have arm1_0 : Evidence B N (769165313273+521838526464*j) (115505072489+78364164096*j) := contact B N 769165313273 521838526464 17 115505072489 78364164096 j (by decide +kernel)

  have arm1_1 : Evidence B N (102671175545+69657034752*j) (115505072489+78364164096*j) := contact B N 102671175545 69657034752 3 115505072489 78364164096 j (by decide +kernel)

  have arm1_2 : Evidence B N (11407908394+7739670528*j) (102671175545+69657034752*j) := by
    have step := earlier filing17466 donor17467 j member17467 (by decide +kernel)
    have target : 9*parent donor17467 j-1=(102671175545+69657034752*j) := by dsimp[parent,donor17467];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (11407908394+7739670528*j) (9399827+6377292*j) := contact B N 11407908394 7739670528 15 9399827 6377292 j (by decide +kernel)

  have arm1_4 : Evidence B N (8355401+5668704*j) (9399827+6377292*j) := contact B N 8355401 5668704 3 9399827 6377292 j (by decide +kernel)

  have arm1_5 : Evidence B N (928378+629856*j) (8355401+5668704*j) := by
    have step := earlier filing17466 donor17468 j member17468 (by decide +kernel)
    have target : 9*parent donor17468 j-1=(8355401+5668704*j) := by dsimp[parent,donor17468];omega
    rw [target] at step
    exact step

  have arm1_6 : Evidence B N (928378+629856*j) (348142+236196*j) := contact B N 928378 629856 3 348142 236196 j (by decide +kernel)

  have arm1_7 : Evidence B N (348142+236196*j) 1 := interval filing17466 348142 236196 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(((arm0_0.join arm0_1.flip).join arm0_2).join arm0_3.flip),(((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5.flip).join arm1_6).join arm1_7)⟩

def receipts17466 : List Receipt := [
  ⟨11550,9,0,20,2520611839,4294967296,(34492516399,58773123072)⟩,
  ⟨42970,12,0,25,11113095167,137438953472,(128312133679,1586874322944)⟩,
  ⟨243773,14,0,28,56039014399,1099511627776,(727906678831,14281868906496)⟩,
  ⟨645379,14,0,28,148360429567,1099511627776,(1927095769135,14281868906496)⟩,
  ⟨1649394,14,1,29,379163967487,1099511627776,(7387602742343,21422803359744)⟩,
  ⟨2251803,14,2,30,517646090239,1099511627776,(15128667293291,32134205039616)⟩,
  ⟨161523,16,6,37,33005633535,8796093022208,(1831268863190,488038239039168)⟩,
  ⟨11899991,16,0,31,2431624019967,8796093022208,(35533187127343,128536820158464)⟩,
  ⟨12502400,16,0,31,2554719240191,8796093022208,(37331970762799,128536820158464)⟩,
  ⟨40798608,16,0,31,8336717774847,8796093022208,(121823995111471,128536820158464)⟩,
  ⟨3698549,17,6,39,1007673933823,35184372088832,(41931975731798,1464114717117504)⟩,
  ⟨24920705,17,2,35,6789672468479,35184372088832,(167428869299819,867623536069632)⟩,
  ⟨41401017,17,0,33,11279750660095,35184372088832,(123622778746927,385610460475392)⟩,
  ⟨44335634,17,0,33,12079290122239,35184372088832,(132385498155055,385610460475392)⟩,
  ⟨52012095,17,0,33,14170749927423,35184372088832,(155307287877679,385610460475392)⟩,
  ⟨67365017,17,1,34,18353669537791,35184372088832,(301726300984391,578415690713088)⟩,
  ⟨94456407,17,0,33,25734746996735,35184372088832,(282045324400687,385610460475392)⟩,
  ⟨102132868,17,0,33,27826206801919,35184372088832,(304967114123311,385610460475392)⟩,
  ⟨123355024,17,0,33,33608205336575,35184372088832,(368336132384815,385610460475392)⟩,
  ⟨376329811,19,0,36,91139066560511,281474976710656,(1123714798770223,3470494144278528)⟩,
  ⟨645221215,19,0,36,156258838511615,281474976710656,(1926620228851759,3470494144278528)⟩,
  ⟨824482151,19,0,36,199672019812351,281474976710656,(2461890515572783,3470494144278528)⟩,
  ⟨1003743087,19,0,36,243085201113087,281474976710656,(2997160802293807,3470494144278528)⟩]

theorem checked17466 : receipts17466.all (checked filing17466)=true := by decide +kernel

theorem original17466 (k : ℕ) (hit : ∃ c ∈ receipts17466, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing17466 k) (Nat.size (issuer filing17466 k)) (issuer filing17466 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing17466 k)) : Q P (buyer filing17466 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing17466 paths17466 c (List.all_eq_true.mp checked17466 c mem) k readout inv live below
#print axioms original17466

end CollatzConjecture.OneFamilyFundedIssuer17466
