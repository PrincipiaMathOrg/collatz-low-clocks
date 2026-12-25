import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer17470
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing17470 : Filing := ⟨5396527,2985984,104790165418,57982058496⟩

private def donor17469 : RequestRay := ⟨5396527,2985984,43172218,23887872⟩

private theorem member17469 : donor17469 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[0]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor17469 59 (by decide +kernel)

private def donor17471 : RequestRay := ⟨5396527,2985984,13987798570,7739670528⟩

private theorem member17471 : donor17471 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[0]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor17471 61 (by decide +kernel)

private def donor17472 : RequestRay := ⟨5396527,2985984,1138330,629856⟩

private theorem member17472 : donor17472 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[0]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor17472 62 (by decide +kernel)

theorem paths17470 (j : ℕ) : Paths filing17470 j := by
  let B := buyer filing17470 j
  let N := issuer filing17470 j
  have up : 9*B-1=(943111488761+521838526464*j) := by dsimp[B,buyer,filing17470];omega

  have arm0_0 : Evidence B N (104790165418+57982058496*j) (388549961+214990848*j) := contact B N 104790165418 57982058496 16 388549961 214990848 j (by decide +kernel)

  have arm0_1 : Evidence B N (43172218+23887872*j) (388549961+214990848*j) := by
    have step := earlier filing17470 donor17469 j member17469 (by decide +kernel)
    have target : 9*parent donor17469 j-1=(388549961+214990848*j) := by dsimp[parent,donor17469];omega
    rw [target] at step
    exact step

  have arm0_2 : Evidence B N (43172218+23887872*j) (8094791+4478976*j) := contact B N 43172218 23887872 4 8094791 4478976 j (by decide +kernel)

  have arm0_3 : Evidence B N (5396527+2985984*j) (8094791+4478976*j) := contact B N 5396527 2985984 1 8094791 4478976 j (by decide +kernel)

  have arm1_0 : Evidence B N (943111488761+521838526464*j) (141626460521+78364164096*j) := contact B N 943111488761 521838526464 17 141626460521 78364164096 j (by decide +kernel)

  have arm1_1 : Evidence B N (125890187129+69657034752*j) (141626460521+78364164096*j) := contact B N 125890187129 69657034752 3 141626460521 78364164096 j (by decide +kernel)

  have arm1_2 : Evidence B N (13987798570+7739670528*j) (125890187129+69657034752*j) := by
    have step := earlier filing17470 donor17471 j member17471 (by decide +kernel)
    have target : 9*parent donor17471 j-1=(125890187129+69657034752*j) := by dsimp[parent,donor17471];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (13987798570+7739670528*j) (11525591+6377292*j) := contact B N 13987798570 7739670528 15 11525591 6377292 j (by decide +kernel)

  have arm1_4 : Evidence B N (10244969+5668704*j) (11525591+6377292*j) := contact B N 10244969 5668704 3 11525591 6377292 j (by decide +kernel)

  have arm1_5 : Evidence B N (1138330+629856*j) (10244969+5668704*j) := by
    have step := earlier filing17470 donor17472 j member17472 (by decide +kernel)
    have target : 9*parent donor17472 j-1=(10244969+5668704*j) := by dsimp[parent,donor17472];omega
    rw [target] at step
    exact step

  have arm1_6 : Evidence B N (1138330+629856*j) (426874+236196*j) := contact B N 1138330 629856 3 426874 236196 j (by decide +kernel)

  have arm1_7 : Evidence B N (426874+236196*j) 1 := interval filing17470 426874 236196 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(((arm0_0.join arm0_1.flip).join arm0_2).join arm0_3.flip),(((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5.flip).join arm1_6).join arm1_7)⟩

def receipts17470 : List Receipt := [
  ⟨3725,10,0,22,1084286975,17179869184,(11128186927,176319369216)⟩,
  ⟨192973,12,2,27,49906302975,137438953472,(1296494295659,3570467226624)⟩,
  ⟨310707,12,0,25,80354156543,137438953472,(927771527215,1586874322944)⟩,
  ⟨109904,14,0,28,25265209343,1099511627776,(328176982063,14281868906496)⟩,
  ⟨511510,14,0,28,117586624511,1099511627776,(1527366072367,14281868906496)⟩,
  ⟨2519540,14,6,34,579193700351,1099511627776,(28565073442262,54226471004352)⟩,
  ⟨3925161,14,11,39,902318653439,1099511627776,(37547864054408,45753584909922)⟩,
  ⟨7384759,16,0,31,1508989337599,8796093022208,(22050777614383,128536820158464)⟩,
  ⟨21532863,16,0,31,4399988604927,8796093022208,(64296789788719,128536820158464)⟩,
  ⟨22135272,16,0,31,4523083825151,8796093022208,(66095573424175,128536820158464)⟩,
  ⟨37488194,16,1,32,7660273532927,8796093022208,(167908729304135,192805230237696)⟩,
  ⟨38090603,16,2,33,7783368753151,8796093022208,(255910357135979,289207845356544)⟩,
  ⟨3847733,17,0,33,1048319361023,35184372088832,(11489274570799,385610460475392)⟩,
  ⟨32746350,17,0,33,8921777700863,35184372088832,(97780082554927,385610460475392)⟩,
  ⟨34553577,17,2,35,9414158581759,35184372088832,(232146975287915,867623536069632)⟩,
  ⟨79932506,17,0,33,21777695113215,35184372088832,(238677189392431,385610460475392)⟩,
  ⟨104089279,17,0,33,28359233110015,35184372088832,(310808927062063,385610460475392)⟩,
  ⟨111765740,17,0,33,30450692915199,35184372088832,(333730716784687,385610460475392)⟩,
  ⟨127118662,17,1,34,34633612525567,35184372088832,(569361444344903,578415690713088)⟩,
  ⟨109394818,19,0,36,26493095772159,281474976710656,(326651181627439,3470494144278528)⟩,
  ⟨285721137,19,0,36,69195575328767,281474976710656,(853158748940335,3470494144278528)⟩,
  ⟨375351605,19,0,36,90902165979135,281474976710656,(1120793892300847,3470494144278528)⟩,
  ⟨913134413,19,0,36,221141709881343,281474976710656,(2726604752463919,3470494144278528)⟩,
  ⟨1002764881,19,0,36,242848300531711,281474976710656,(2994239895824431,3470494144278528)⟩,
  ⟨1092395349,19,0,36,264554891182079,281474976710656,(3261875039184943,3470494144278528)⟩]

theorem checked17470 : receipts17470.all (checked filing17470)=true := by decide +kernel

theorem original17470 (k : ℕ) (hit : ∃ c ∈ receipts17470, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing17470 k) (Nat.size (issuer filing17470 k)) (issuer filing17470 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing17470 k)) : Q P (buyer filing17470 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing17470 paths17470 c (List.all_eq_true.mp checked17470 c mem) k readout inv live below
#print axioms original17470

end CollatzConjecture.OneFamilyFundedIssuer17470
