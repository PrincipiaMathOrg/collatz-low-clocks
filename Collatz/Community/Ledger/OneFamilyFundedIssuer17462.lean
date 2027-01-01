import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer17462
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing17462 : Filing := ⟨3405871,2985984,66135459754,57982058496⟩

private def donor17461 : RequestRay := ⟨3405871,2985984,27246970,23887872⟩

private theorem member17461 : donor17461 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[0]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor17461 51 (by decide +kernel)

private def donor17463 : RequestRay := ⟨3405871,2985984,8828018218,7739670528⟩

private theorem member17463 : donor17463 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[0]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor17463 53 (by decide +kernel)

private def donor17464 : RequestRay := ⟨3405871,2985984,718426,629856⟩

private theorem member17464 : donor17464 ∈ paperRequests :=
  member numericGroup17 (numericGroup17[0]'(by decide))
    (List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor17464 54 (by decide +kernel)

theorem paths17462 (j : ℕ) : Paths filing17462 j := by
  let B := buyer filing17462 j
  let N := issuer filing17462 j
  have up : 9*B-1=(595219137785+521838526464*j) := by dsimp[B,buyer,filing17462];omega

  have arm0_0 : Evidence B N (66135459754+57982058496*j) (245222729+214990848*j) := contact B N 66135459754 57982058496 16 245222729 214990848 j (by decide +kernel)

  have arm0_1 : Evidence B N (27246970+23887872*j) (245222729+214990848*j) := by
    have step := earlier filing17462 donor17461 j member17461 (by decide +kernel)
    have target : 9*parent donor17461 j-1=(245222729+214990848*j) := by dsimp[parent,donor17461];omega
    rw [target] at step
    exact step

  have arm0_2 : Evidence B N (27246970+23887872*j) (5108807+4478976*j) := contact B N 27246970 23887872 4 5108807 4478976 j (by decide +kernel)

  have arm0_3 : Evidence B N (3405871+2985984*j) (5108807+4478976*j) := contact B N 3405871 2985984 1 5108807 4478976 j (by decide +kernel)

  have arm1_0 : Evidence B N (595219137785+521838526464*j) (89383684457+78364164096*j) := contact B N 595219137785 521838526464 17 89383684457 78364164096 j (by decide +kernel)

  have arm1_1 : Evidence B N (79452163961+69657034752*j) (89383684457+78364164096*j) := contact B N 79452163961 69657034752 3 89383684457 78364164096 j (by decide +kernel)

  have arm1_2 : Evidence B N (8828018218+7739670528*j) (79452163961+69657034752*j) := by
    have step := earlier filing17462 donor17463 j member17463 (by decide +kernel)
    have target : 9*parent donor17463 j-1=(79452163961+69657034752*j) := by dsimp[parent,donor17463];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (8828018218+7739670528*j) (7274063+6377292*j) := contact B N 8828018218 7739670528 15 7274063 6377292 j (by decide +kernel)

  have arm1_4 : Evidence B N (6465833+5668704*j) (7274063+6377292*j) := contact B N 6465833 5668704 3 7274063 6377292 j (by decide +kernel)

  have arm1_5 : Evidence B N (718426+629856*j) (6465833+5668704*j) := by
    have step := earlier filing17462 donor17464 j member17464 (by decide +kernel)
    have target : 9*parent donor17464 j-1=(6465833+5668704*j) := by dsimp[parent,donor17464];omega
    rw [target] at step
    exact step

  have arm1_6 : Evidence B N (718426+629856*j) (269410+236196*j) := contact B N 718426 629856 3 269410 236196 j (by decide +kernel)

  have arm1_7 : Evidence B N (269410+236196*j) 1 := interval filing17462 269410 236196 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(((arm0_0.join arm0_1.flip).join arm0_2).join arm0_3.flip),(((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5.flip).join arm1_6).join arm1_7)⟩

def receipts17462 : List Receipt := [
  ⟨275,7,0,17,67787775,536870912,(824551471,6530347008)⟩,
  ⟨58741,10,0,22,17090590719,17179869184,(175403092015,176319369216)⟩,
  ⟨47004,12,0,25,12156264447,137438953472,(140356597807,1586874322944)⟩,
  ⟨460711,12,6,31,119147364351,137438953472,(5223281508758,6025163444928)⟩,
  ⟨4759005,14,0,28,1094003032063,1099511627776,(14210316191791,14281868906496)⟩,
  ⟨2869528,16,0,31,586354655231,8796093022208,(8568368101423,128536820158464)⟩,
  ⟨4676755,16,2,33,955640315903,8796093022208,(31420617767531,289207845356544)⟩,
  ⟨11148398,16,1,32,2278044729343,8796093022208,(49933412189255,192805230237696)⟩,
  ⟨17017632,16,0,31,3477353922559,8796093022208,(50814380275759,128536820158464)⟩,
  ⟨20632086,16,11,42,4215925243903,8796093022208,(197365266397766,411782264189298)⟩,
  ⟨31165736,16,0,31,6368353189887,8796093022208,(93060392450095,128536820158464)⟩,
  ⟨33575372,16,6,37,6860734070783,8796093022208,(380657704047446,488038239039168)⟩,
  ⟨7611372,17,1,34,2073726550015,35184372088832,(34091157623879,578415690713088)⟩,
  ⟨34702762,17,0,33,9454804008959,35184372088832,(103621895493679,385610460475392)⟩,
  ⟨42379223,17,0,33,11546263814143,35184372088832,(126543685216303,385610460475392)⟩,
  ⟨73085067,17,6,39,19912103034879,35184372088832,(828595236218006,1464114717117504)⟩,
  ⟨84823535,17,0,33,23110260883455,35184372088832,(253281721739311,385610460475392)⟩,
  ⟨94307223,17,2,35,25694101569535,35184372088832,(633599690328683,867623536069632)⟩,
  ⟨113722152,17,0,33,30983719223295,35184372088832,(339572529723439,385610460475392)⟩,
  ⟨121398613,17,0,33,33075179028479,35184372088832,(362494319446063,385610460475392)⟩,
  ⟨18786145,19,0,36,4549604540415,281474976710656,(56095131797551,3470494144278528)⟩,
  ⟨377308017,19,0,36,91375967141887,281474976710656,(1126635705239599,3470494144278528)⟩,
  ⟨466938485,19,0,36,113082557792255,281474976710656,(1394270848600111,3470494144278528)⟩,
  ⟨732895272,19,0,36,177491627999231,281474976710656,(2188413559273519,3470494144278528)⟩,
  ⟨822525740,19,0,36,199198218649599,281474976710656,(2456048702634031,3470494144278528)⟩]

theorem checked17462 : receipts17462.all (checked filing17462)=true := by decide +kernel

theorem original17462 (k : ℕ) (hit : ∃ c ∈ receipts17462, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing17462 k) (Nat.size (issuer filing17462 k)) (issuer filing17462 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing17462 k)) : Q P (buyer filing17462 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing17462 paths17462 c (List.all_eq_true.mp checked17462 c mem) k readout inv live below
#print axioms original17462

end CollatzConjecture.OneFamilyFundedIssuer17462
