import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer14486
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing14486 : Filing := ⟨677935,497664,7028830090,5159780352⟩

private def donor14485 : RequestRay := ⟨677935,497664,4936572010,3623878656⟩

private theorem member14485 : donor14485 ∈ paperRequests :=
  member numericGroup14 (numericGroup14[2]'(by decide))
    (List.mem_of_getElem? (i:=14) (show verifiedPackedGroups[14]? = some numericGroup14 from rfl))
    (List.getElem_mem (n:=2) (by decide)) donor14485 19 (by decide +kernel)

private def donor14487 : RequestRay := ⟨677935,497664,780981130,573308928⟩

private theorem member14487 : donor14487 ∈ paperRequests :=
  member numericGroup14 (numericGroup14[2]'(by decide))
    (List.mem_of_getElem? (i:=14) (show verifiedPackedGroups[14]? = some numericGroup14 from rfl))
    (List.getElem_mem (n:=2) (by decide)) donor14487 21 (by decide +kernel)

private def donor14488 : RequestRay := ⟨677935,497664,143002,104976⟩

private theorem member14488 : donor14488 ∈ paperRequests :=
  member numericGroup14 (numericGroup14[2]'(by decide))
    (List.mem_of_getElem? (i:=14) (show verifiedPackedGroups[14]? = some numericGroup14 from rfl))
    (List.getElem_mem (n:=2) (by decide)) donor14488 22 (by decide +kernel)

theorem paths14486 (j : ℕ) : Paths filing14486 j := by
  let B := buyer filing14486 j
  let N := issuer filing14486 j
  have up : 9*B-1=(63259470809+46438023168*j) := by dsimp[B,buyer,filing14486];omega

  have arm0_0 : Evidence B N (7028830090+5159780352*j) (104248397+76527504*j) := contact B N 7028830090 5159780352 14 104248397 76527504 j (by decide +kernel)

  have arm0_1 : Evidence B N (7028830169+5159780352*j) (104248397+76527504*j) := contact B N 7028830169 5159780352 14 104248397 76527504 j (by decide +kernel)

  have arm0_2 : Evidence B N (780981130+573308928*j) (7028830169+5159780352*j) := by
    have step := earlier filing14486 donor14487 j member14487 (by decide +kernel)
    have target : 9*parent donor14487 j-1=(7028830169+5159780352*j) := by dsimp[parent,donor14487];omega
    rw [target] at step
    exact step

  have arm0_3 : Evidence B N (780981130+573308928*j) (1447895+1062882*j) := contact B N 780981130 573308928 17 1447895 1062882 j (by decide +kernel)

  have arm0_4 : Evidence B N (1287017+944784*j) (1447895+1062882*j) := contact B N 1287017 944784 3 1447895 1062882 j (by decide +kernel)

  have arm0_5 : Evidence B N (143002+104976*j) (1287017+944784*j) := by
    have step := earlier filing14486 donor14488 j member14488 (by decide +kernel)
    have target : 9*parent donor14488 j-1=(1287017+944784*j) := by dsimp[parent,donor14488];omega
    rw [target] at step
    exact step

  have arm0_6 : Evidence B N (143002+104976*j) (26813+19683*j) := contact B N 143002 104976 4 26813 19683 j (by decide +kernel)

  have arm0_7 : Evidence B N (26813+19683*j) 1 := interval filing14486 26813 19683 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (63259470809+46438023168*j) (416993582+306110016*j) := contact B N 63259470809 46438023168 12 416993582 306110016 j (by decide +kernel)

  have arm1_1 : Evidence B N (44429148089+32614907904*j) (416993582+306110016*j) := contact B N 44429148089 32614907904 21 416993582 306110016 j (by decide +kernel)

  have arm1_2 : Evidence B N (4936572010+3623878656*j) (44429148089+32614907904*j) := by
    have step := earlier filing14486 donor14485 j member14485 (by decide +kernel)
    have target : 9*parent donor14485 j-1=(44429148089+32614907904*j) := by dsimp[parent,donor14485];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (4936572010+3623878656*j) (677935+497664*j) := contact B N 4936572010 3623878656 16 677935 497664 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(((((((arm0_0.join arm0_1.flip).join arm0_2.flip).join arm0_3).join arm0_4.flip).join arm0_5.flip).join arm0_6).join arm0_7),(((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3)⟩

def receipts14486 : List Receipt := [
  ⟨89924,11,0,21,2180259839,4294967296,(44752615471,88159684608)⟩,
  ⟨4414058,15,6,33,84558872575,274877906944,(8340665320982,27113235502176)⟩,
  ⟨7517997,15,0,27,144020144127,274877906944,(3741437136943,7140934453248)⟩,
  ⟨6714785,16,0,29,171510988799,1099511627776,(3341707440175,21422803359744)⟩,
  ⟨12446178,16,11,40,317903863807,1099511627776,(19843230019340,68630377364883)⟩,
  ⟨13943693,16,1,30,356153819135,1099511627776,(10408912066631,32134205039616)⟩,
  ⟨22670116,16,0,29,579046604799,1099511627776,(11282101286959,21422803359744)⟩,
  ⟨4012452,18,6,38,91099758591,8796093022208,(7581803474774,732057358558752)⟩,
  ⟨21172601,18,6,38,480708132863,8796093022208,(40007071900406,732057358558752)⟩,
  ⟨68126473,18,0,32,1546760749055,8796093022208,(33904093737007,192805230237696)⟩,
  ⟨113290133,18,11,43,2572167938047,8796093022208,(180621066886805,617673396283947)⟩,
  ⟨207197877,18,0,32,4704273170431,8796093022208,(103114924937263,192805230237696)⟩,
  ⟨282155260,18,0,32,6406124601343,8796093022208,(140418515990575,192805230237696)⟩,
  ⟨322792345,18,0,32,7328759283711,8796093022208,(160642130260015,192805230237696)⟩,
  ⟨333635707,18,2,34,7574949724159,8796093022208,(373586582624363,433811768034816)⟩,
  ⟨501605728,20,1,36,10123185487871,70368744177664,(374446670545991,2602870608208896)⟩,
  ⟨796908685,20,0,35,16082859458559,70368744177664,(396592764489775,1735247072139264)⟩,
  ⟨1246652983,20,11,46,25159400423423,70368744177664,(1987567525987355,5559060566555523)⟩,
  ⟨2357434003,20,6,41,47576692817919,70368744177664,(4454531856754742,6588516227028768)⟩,
  ⟨2404387875,20,0,35,48524295143423,70368744177664,(1196577288101935,1735247072139264)⟩,
  ⟨2640998492,20,2,37,53299466207231,70368744177664,(2957242216951403,3904305912313344)⟩,
  ⟨2664475428,20,0,35,53773267369983,70368744177664,(1326013500078127,1735247072139264)⟩,
  ⟨2948039917,20,0,35,59496040759295,70368744177664,(1467133337931823,1735247072139264)⟩,
  ⟨3125958194,20,11,46,63086708916223,70368744177664,(4983787047904508,5559060566555523)⟩,
  ⟨4017736299,22,0,38,72074827661311,562949953421312,(1999482718183471,15617223649253376)⟩,
  ⟨12066870717,22,0,38,216469564555263,562949953421312,(6005247149183023,15617223649253376)⟩,
  ⟨19300527072,22,0,38,346235307294719,562949953421312,(9605177505437743,15617223649253376)⟩,
  ⟨26806009448,22,0,38,480877381419007,562949953421312,(13340385886607407,15617223649253376)⟩,
  ⟨27621487511,22,0,38,495506375573503,562949953421312,(13746219961352239,15617223649253376)⟩,
  ⟨27893313532,22,0,38,500382706958335,562949953421312,(13881497986267183,15617223649253376)⟩]

theorem checked14486 : receipts14486.all (checked filing14486)=true := by decide +kernel

theorem original14486 (k : ℕ) (hit : ∃ c ∈ receipts14486, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing14486 k) (Nat.size (issuer filing14486 k)) (issuer filing14486 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing14486 k)) : Q P (buyer filing14486 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing14486 paths14486 c (List.all_eq_true.mp checked14486 c mem) k readout inv live below
#print axioms original14486

end CollatzConjecture.OneFamilyFundedIssuer14486
