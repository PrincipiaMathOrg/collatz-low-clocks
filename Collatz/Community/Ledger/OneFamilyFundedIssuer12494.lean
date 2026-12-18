import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12494
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12494 : Filing := ⟨652287,497664,2374907914,1811939328⟩

private def donor12495 : RequestRay := ⟨652287,497664,1335885706,1019215872⟩

private theorem member12495 : donor12495 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[3]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=3) (by decide)) donor12495 13 (by decide +kernel)

private def donor12496 : RequestRay := ⟨652287,497664,791635978,603979776⟩

private theorem member12496 : donor12496 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[3]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=3) (by decide)) donor12496 14 (by decide +kernel)

private def donor12497 : RequestRay := ⟨652287,497664,148431754,113246208⟩

private theorem member12497 : donor12497 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[3]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=3) (by decide)) donor12497 15 (by decide +kernel)

theorem paths12494 (j : ℕ) : Paths filing12494 j := by
  let B := buyer filing12494 j
  let N := issuer filing12494 j
  have up : 9*B-1=(21374171225+16307453952*j) := by dsimp[B,buyer,filing12494];omega

  have arm0_0 : Evidence B N (2374907914+1811939328*j) (250478570+191102976*j) := contact B N 2374907914 1811939328 8 250478570 191102976 j (by decide +kernel)

  have arm0_1 : Evidence B N (1335885706+1019215872*j) (250478570+191102976*j) := contact B N 1335885706 1019215872 4 250478570 191102976 j (by decide +kernel)

  have arm0_2 : Evidence B N (1335885706+1019215872*j) (12022971353+9172942848*j) := by
    have step := earlier filing12494 donor12495 j member12495 (by decide +kernel)
    have target : 9*parent donor12495 j-1=(12022971353+9172942848*j) := by dsimp[parent,donor12495];omega
    rw [target] at step
    exact step

  have arm0_3 : Evidence B N (12022971353+9172942848*j) (89159609+68024448*j) := contact B N 12022971353 9172942848 15 89159609 68024448 j (by decide +kernel)

  have arm0_4 : Evidence B N (7124723801+5435817984*j) (89159609+68024448*j) := contact B N 7124723801 5435817984 19 89159609 68024448 j (by decide +kernel)

  have arm0_5 : Evidence B N (791635978+603979776*j) (7124723801+5435817984*j) := by
    have step := earlier filing12494 donor12496 j member12496 (by decide +kernel)
    have target : 9*parent donor12496 j-1=(7124723801+5435817984*j) := by dsimp[parent,donor12496];omega
    rw [target] at step
    exact step

  have arm0_6 : Evidence B N (791635978+603979776*j) (35223551+26873856*j) := contact B N 791635978 603979776 14 35223551 26873856 j (by decide +kernel)

  have arm0_7 : Evidence B N (1335885785+1019215872*j) (35223551+26873856*j) := contact B N 1335885785 1019215872 10 35223551 26873856 j (by decide +kernel)

  have arm0_8 : Evidence B N (148431754+113246208*j) (1335885785+1019215872*j) := by
    have step := earlier filing12494 donor12497 j member12497 (by decide +kernel)
    have target : 9*parent donor12497 j-1=(1335885785+1019215872*j) := by dsimp[parent,donor12497];omega
    rw [target] at step
    exact step

  have arm0_9 : Evidence B N (148431754+113246208*j) (10192+7776*j) := contact B N 148431754 113246208 17 10192 7776 j (by decide +kernel)

  have arm0_10 : Evidence B N (10192+7776*j) 1 := interval filing12494 10192 7776 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (21374171225+16307453952*j) (11144951+8503056*j) := contact B N 21374171225 16307453952 22 11144951 8503056 j (by decide +kernel)

  have arm1_1 : Evidence B N (652287+497664*j) (11144951+8503056*j) := contact B N 652287 497664 7 11144951 8503056 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨((((((((((arm0_0.join arm0_1.flip).join arm0_2).join arm0_3).join arm0_4.flip).join arm0_5.flip).join arm0_6).join arm0_7.flip).join arm0_8.flip).join arm0_9).join arm0_10),(arm1_0.join arm1_1.flip)⟩

def receipts12494 : List Receipt := [
  ⟨39972643,16,1,28,255248171007,274877906944,(29839419087359,32134205039616)⟩,
  ⟨527032269,19,1,33,3988624769023,8796093022208,(393427481657855,867623536069632)⟩,
  ⟨405121014,21,3,38,2725324521471,70368744177664,(680447739252095,17569376605410048)⟩,
  ⟨7673992773,21,1,36,51624378630143,70368744177664,(5728604910051839,7808611824626688)⟩,
  ⟨7945818794,21,1,36,53453002899455,70368744177664,(5931521947424255,7808611824626688)⟩,
  ⟨168510397,22,1,38,1511467778047,281474976710656,(125792338297343,23425835473880064)⟩,
  ⟨5227558584,22,4,41,46889013608447,281474976710656,(13170436561237823,79062194724345216)⟩,
  ⟨15994953212,22,1,38,143468038979583,281474976710656,(11940168593923583,23425835473880064)⟩,
  ⟨29918613880,22,2,39,268357450334207,281474976710656,(33501188381914367,35138753210820096)⟩,
  ⟨31277743985,22,1,38,280548278796287,281474976710656,(23348710774804991,23425835473880064)⟩,
  ⟨19475868379,24,1,41,155280348282879,2251799813685248,(14538657842428415,210832519264920576)⟩,
  ⟨41720489486,24,2,42,332635855388671,2251799813685248,(46716267780479231,316248778897380864)⟩,
  ⟨43351445612,24,1,41,345639405748223,2251799813685248,(32361680744553983,210832519264920576)⟩,
  ⟨137222798418,24,1,41,1094072085250047,2251799813685248,(102436270128821759,210832519264920576)⟩,
  ⟨158651941462,24,3,43,1264925817176063,2251799813685248,(266474339312840063,474373168346071296)⟩,
  ⟨161098375651,24,1,41,1284431142715391,2251799813685248,(120259293030947327,210832519264920576)⟩,
  ⟨208034052054,24,1,41,1658647482466303,2251799813685248,(155296587723081215,210832519264920576)⟩,
  ⟨266499778042,24,1,41,2124792463359999,2251799813685248,(198941018310219263,210832519264920576)⟩,
  ⟨225736865463,26,1,44,1599814517129215,18014398509481984,(168511667121646079,1897492673384285184)⟩,
  ⟨343483795502,26,1,44,2434296061100031,18014398509481984,(256409279408039423,1897492673384285184)⟩,
  ⟨461230725541,26,1,44,3268777605070847,18014398509481984,(344306891694432767,1897492673384285184)⟩,
  ⟨1320049384569,26,1,44,9355291455913983,18014398509481984,(985411585384198655,1897492673384285184)⟩]

theorem checked12494 : receipts12494.all (checked filing12494)=true := by decide +kernel

theorem original12494 (k : ℕ) (hit : ∃ c ∈ receipts12494, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12494 k) (Nat.size (issuer filing12494 k)) (issuer filing12494 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12494 k)) : Q P (buyer filing12494 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12494 paths12494 c (List.all_eq_true.mp checked12494 c mem) k readout inv live below
#print axioms original12494

end CollatzConjecture.OneFamilyFundedIssuer12494
