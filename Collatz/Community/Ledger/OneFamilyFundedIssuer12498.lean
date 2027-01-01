import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12498
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12498 : Filing := ⟨818175,497664,2978887690,1811939328⟩

private def donor12499 : RequestRay := ⟨818175,497664,1675624330,1019215872⟩

private theorem member12499 : donor12499 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[3]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=3) (by decide)) donor12499 17 (by decide +kernel)

private def donor12500 : RequestRay := ⟨818175,497664,418906090,254803968⟩

private theorem member12500 : donor12500 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[3]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=3) (by decide)) donor12500 18 (by decide +kernel)

private def donor12501 : RequestRay := ⟨818175,497664,186180490,113246208⟩

private theorem member12501 : donor12501 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[3]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=3) (by decide)) donor12501 19 (by decide +kernel)

theorem paths12498 (j : ℕ) : Paths filing12498 j := by
  let B := buyer filing12498 j
  let N := issuer filing12498 j
  have up : 9*B-1=(26809989209+16307453952*j) := by dsimp[B,buyer,filing12498];omega

  have arm0_0 : Evidence B N (2978887690+1811939328*j) (314179562+191102976*j) := contact B N 2978887690 1811939328 8 314179562 191102976 j (by decide +kernel)

  have arm0_1 : Evidence B N (1675624330+1019215872*j) (314179562+191102976*j) := contact B N 1675624330 1019215872 4 314179562 191102976 j (by decide +kernel)

  have arm0_2 : Evidence B N (1675624330+1019215872*j) (15080618969+9172942848*j) := by
    have step := earlier filing12498 donor12499 j member12499 (by decide +kernel)
    have target : 9*parent donor12499 j-1=(15080618969+9172942848*j) := by dsimp[parent,donor12499];omega
    rw [target] at step
    exact step

  have arm0_3 : Evidence B N (15080618969+9172942848*j) (141540446+86093442*j) := contact B N 15080618969 9172942848 21 141540446 86093442 j (by decide +kernel)

  have arm0_4 : Evidence B N (3770154809+2293235712*j) (141540446+86093442*j) := contact B N 3770154809 2293235712 19 141540446 86093442 j (by decide +kernel)

  have arm0_5 : Evidence B N (418906090+254803968*j) (3770154809+2293235712*j) := by
    have step := earlier filing12498 donor12500 j member12500 (by decide +kernel)
    have target : 9*parent donor12500 j-1=(3770154809+2293235712*j) := by dsimp[parent,donor12500];omega
    rw [target] at step
    exact step

  have arm0_6 : Evidence B N (418906090+254803968*j) (44181503+26873856*j) := contact B N 418906090 254803968 8 44181503 26873856 j (by decide +kernel)

  have arm0_7 : Evidence B N (1675624409+1019215872*j) (44181503+26873856*j) := contact B N 1675624409 1019215872 10 44181503 26873856 j (by decide +kernel)

  have arm0_8 : Evidence B N (186180490+113246208*j) (1675624409+1019215872*j) := by
    have step := earlier filing12498 donor12501 j member12501 (by decide +kernel)
    have target : 9*parent donor12501 j-1=(1675624409+1019215872*j) := by dsimp[parent,donor12501];omega
    rw [target] at step
    exact step

  have arm0_9 : Evidence B N (186180490+113246208*j) (12784+7776*j) := contact B N 186180490 113246208 17 12784 7776 j (by decide +kernel)

  have arm0_10 : Evidence B N (12784+7776*j) 1 := interval filing12498 12784 7776 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (26809989209+16307453952*j) (13979303+8503056*j) := contact B N 26809989209 16307453952 22 13979303 8503056 j (by decide +kernel)

  have arm1_1 : Evidence B N (818175+497664*j) (13979303+8503056*j) := contact B N 818175 497664 7 13979303 8503056 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨((((((((((arm0_0.join arm0_1.flip).join arm0_2).join arm0_3).join arm0_4.flip).join arm0_5.flip).join arm0_6).join arm0_7.flip).join arm0_8.flip).join arm0_9).join arm0_10),(arm1_0.join arm1_1.flip)⟩

def receipts12498 : List Receipt := [
  ⟨2779840,14,1,25,19969736703,34359738368,(2075140667903,3570467226624)⟩,
  ⟨49003106,17,1,30,417217118207,1099511627776,(36580623843839,96402615118848)⟩,
  ⟨164597574,19,1,33,1245688365055,8796093022208,(122871431827967,867623536069632)⟩,
  ⟨1129990403,19,2,34,8551862894591,8796093022208,(1265299975657727,1301435304104448)⟩,
  ⟨8127036141,21,1,36,54672085745663,70368744177664,(6066799972339199,7808611824626688)⟩,
  ⟨77901723,22,1,38,698745880575,281474976710656,(58153325839871,23425835473880064)⟩,
  ⟨14273388412,22,2,39,128026322927615,281474976710656,(15982541035847423,35138753210820096)⟩,
  ⟨15632518517,22,1,38,140217151389695,281474976710656,(11669612544093695,23425835473880064)⟩,
  ⟨15904344538,22,1,38,142655317082111,281474976710656,(11872529581466111,23425835473880064)⟩,
  ⟨2471512806,24,2,42,19705276399615,2251799813685248,(2767461637282559,316248778897380864)⟩,
  ⟨4102468932,24,1,41,32708826759167,2251799813685248,(3062476649089535,210832519264920576)⟩,
  ⟨97973821738,24,1,41,781141506260991,2251799813685248,(73137066033357311,210832519264920576)⟩,
  ⟨119402964782,24,3,43,951995238187007,2251799813685248,(200551130098045055,474373168346071296)⟩,
  ⟨121849398971,24,1,41,971500563726335,2251799813685248,(90960088935482879,210832519264920576)⟩,
  ⟨239596329010,24,1,41,1910292300693503,2251799813685248,(178857701221876223,210832519264920576)⟩,
  ⟨260209993991,24,4,44,2074644257439743,2251799813685248,(655579303904923199,711559752519106944)⟩,
  ⟨262656428180,24,1,41,2094149582979071,2251799813685248,(196071973011884543,210832519264920576)⟩,
  ⟨198017938368,26,1,44,1403368350154751,18014398509481984,(147819598921185791,1897492673384285184)⟩,
  ⟨786752588563,26,1,44,5575776070008831,18014398509481984,(587307660353152511,1897492673384285184)⟩,
  ⟨1527824317552,26,1,44,10827808376881151,18014398509481984,(1140514741756525055,1897492673384285184)⟩,
  ⟨1763318177630,26,1,44,12496771464822783,18014398509481984,(1316309966329311743,1897492673384285184)⟩,
  ⟨1998812037708,26,1,44,14165734552764415,18014398509481984,(1492105190902098431,1897492673384285184)⟩]

theorem checked12498 : receipts12498.all (checked filing12498)=true := by decide +kernel

theorem original12498 (k : ℕ) (hit : ∃ c ∈ receipts12498, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12498 k) (Nat.size (issuer filing12498 k)) (issuer filing12498 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12498 k)) : Q P (buyer filing12498 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12498 paths12498 c (List.all_eq_true.mp checked12498 c mem) k readout inv live below
#print axioms original12498

end CollatzConjecture.OneFamilyFundedIssuer12498
