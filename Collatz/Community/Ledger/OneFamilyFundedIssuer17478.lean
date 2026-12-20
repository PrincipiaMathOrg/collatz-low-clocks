import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer17478
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing17478 : Filing := ⟨4898863,2985984,95126489002,57982058496⟩

private def donor17477 : RequestRay := ⟨4898863,2985984,39190906,23887872⟩

private theorem member17477 : donor17477 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[1]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor17477 3 (by decide +kernel)

private def donor17479 : RequestRay := ⟨4898863,2985984,12697853482,7739670528⟩

private theorem member17479 : donor17479 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[1]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor17479 5 (by decide +kernel)

private def donor17480 : RequestRay := ⟨4898863,2985984,1033354,629856⟩

private theorem member17480 : donor17480 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[1]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor17480 6 (by decide +kernel)

theorem paths17478 (j : ℕ) : Paths filing17478 j := by
  let B := buyer filing17478 j
  let N := issuer filing17478 j
  have up : 9*B-1=(856138401017+521838526464*j) := by dsimp[B,buyer,filing17478];omega

  have arm0_0 : Evidence B N (95126489002+57982058496*j) (352718153+214990848*j) := contact B N 95126489002 57982058496 16 352718153 214990848 j (by decide +kernel)

  have arm0_1 : Evidence B N (39190906+23887872*j) (352718153+214990848*j) := by
    have step := earlier filing17478 donor17477 j member17477 (by decide +kernel)
    have target : 9*parent donor17477 j-1=(352718153+214990848*j) := by dsimp[parent,donor17477];omega
    rw [target] at step
    exact step

  have arm0_2 : Evidence B N (39190906+23887872*j) (7348295+4478976*j) := contact B N 39190906 23887872 4 7348295 4478976 j (by decide +kernel)

  have arm0_3 : Evidence B N (4898863+2985984*j) (7348295+4478976*j) := contact B N 4898863 2985984 1 7348295 4478976 j (by decide +kernel)

  have arm1_0 : Evidence B N (856138401017+521838526464*j) (128565766505+78364164096*j) := contact B N 856138401017 521838526464 17 128565766505 78364164096 j (by decide +kernel)

  have arm1_1 : Evidence B N (114280681337+69657034752*j) (128565766505+78364164096*j) := contact B N 114280681337 69657034752 3 128565766505 78364164096 j (by decide +kernel)

  have arm1_2 : Evidence B N (12697853482+7739670528*j) (114280681337+69657034752*j) := by
    have step := earlier filing17478 donor17479 j member17479 (by decide +kernel)
    have target : 9*parent donor17479 j-1=(114280681337+69657034752*j) := by dsimp[parent,donor17479];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (12697853482+7739670528*j) (10462709+6377292*j) := contact B N 12697853482 7739670528 15 10462709 6377292 j (by decide +kernel)

  have arm1_4 : Evidence B N (9300185+5668704*j) (10462709+6377292*j) := contact B N 9300185 5668704 3 10462709 6377292 j (by decide +kernel)

  have arm1_5 : Evidence B N (1033354+629856*j) (9300185+5668704*j) := by
    have step := earlier filing17478 donor17480 j member17480 (by decide +kernel)
    have target : 9*parent donor17480 j-1=(9300185+5668704*j) := by dsimp[parent,donor17480];omega
    rw [target] at step
    exact step

  have arm1_6 : Evidence B N (1033354+629856*j) (387508+236196*j) := contact B N 1033354 629856 3 387508 236196 j (by decide +kernel)

  have arm1_7 : Evidence B N (387508+236196*j) 1 := interval filing17478 387508 236196 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(((arm0_0.join arm0_1.flip).join arm0_2).join arm0_3.flip),(((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5.flip).join arm1_6).join arm1_7)⟩

def receipts17478 : List Receipt := [
  ⟨1368,7,0,17,336223231,536870912,(4089724975,6530347008)⟩,
  ⟨29216,10,0,22,8500656127,17179869184,(87243407407,176319369216)⟩,
  ⟨194990,12,6,31,50427887615,137438953472,(2210699786294,6025163444928)⟩,
  ⟨312724,12,0,25,80875741183,137438953472,(933793759279,1586874322944)⟩,
  ⟨2367520,14,0,28,544247218175,1099511627776,(7069381738543,14281868906496)⟩,
  ⟨9642375,16,0,31,1970306678783,8796093022208,(28791982370863,128536820158464)⟩,
  ⟨12052011,16,6,37,2462687559679,8796093022208,(136638584527862,488038239039168)⟩,
  ⟨24392888,16,0,31,4984401166335,8796093022208,(72836778180655,128536820158464)⟩,
  ⟨26200115,16,2,33,5353686827007,8796093022208,(176024540445803,289207845356544)⟩,
  ⟨32671758,16,1,32,6676091240447,8796093022208,(146336027308103,192805230237696)⟩,
  ⟨38540992,16,0,31,7875400433663,8796093022208,(115082790354991,128536820158464)⟩,
  ⟨42155446,16,11,42,8613971755007,8796093022208,(403256398492415,411782264189298)⟩,
  ⟨8514985,17,6,39,2319916990463,35184372088832,(96537877659254,1464114717117504)⟩,
  ⟨20253453,17,0,33,5518074839039,35184372088832,(60476491501615,385610460475392)⟩,
  ⟨29737141,17,2,35,8101915525119,35184372088832,(199787922293867,867623536069632)⟩,
  ⟨49152070,17,0,33,13391533178879,35184372088832,(146767299485743,385610460475392)⟩,
  ⟨56828531,17,0,33,15482992984063,35184372088832,(169689089208367,385610460475392)⟩,
  ⟨72181453,17,1,34,19665912594431,35184372088832,(323299002980423,578415690713088)⟩,
  ⟨99272843,17,0,33,27046990053375,35184372088832,(296427125731375,385610460475392)⟩,
  ⟨106949304,17,0,33,29138449858559,35184372088832,(319348915453999,385610460475392)⟩,
  ⟨151764538,19,0,36,36754139643903,281474976710656,(453166487134255,3470494144278528)⟩,
  ⟨241395006,19,0,36,58460730294271,281474976710656,(720801630494767,3470494144278528)⟩,
  ⟨599916878,19,0,36,145287092895743,281474976710656,(1791342203936815,3470494144278528)⟩,
  ⟨958438750,19,0,36,232113455497215,281474976710656,(2861882777378863,3470494144278528)⟩,
  ⟨1048069218,19,0,36,253820046147583,281474976710656,(3129517920739375,3470494144278528)⟩]

theorem checked17478 : receipts17478.all (checked filing17478)=true := by decide +kernel

theorem original17478 (k : ℕ) (hit : ∃ c ∈ receipts17478, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing17478 k) (Nat.size (issuer filing17478 k)) (issuer filing17478 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing17478 k)) : Q P (buyer filing17478 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing17478 paths17478 c (List.all_eq_true.mp checked17478 c mem) k readout inv live below
#print axioms original17478

end CollatzConjecture.OneFamilyFundedIssuer17478
