import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12578
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12578 : Filing := ⟨773247,497664,2375416522,1528823808⟩

private def donor12575 : RequestRay := ⟨773247,497664,263935162,169869312⟩

private theorem member12575 : donor12575 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[4]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=4) (by decide)) donor12575 29 (by decide +kernel)

private def donor12576 : RequestRay := ⟨773247,497664,105693274,68024448⟩

private theorem member12576 : donor12576 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[4]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=4) (by decide)) donor12576 30 (by decide +kernel)

private def donor12577 : RequestRay := ⟨773247,497664,751596634,483729408⟩

private theorem member12577 : donor12577 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[4]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=4) (by decide)) donor12577 31 (by decide +kernel)

private def donor12579 : RequestRay := ⟨773247,497664,5498650,3538944⟩

private theorem member12579 : donor12579 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[4]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=4) (by decide)) donor12579 33 (by decide +kernel)

theorem paths12578 (j : ℕ) : Paths filing12578 j := by
  let B := buyer filing12578 j
  let N := issuer filing12578 j
  have up : 9*B-1=(21378748697+13759414272*j) := by dsimp[B,buyer,filing12578];omega

  have arm0_0 : Evidence B N (2375416522+1528823808*j) (4954373+3188646*j) := contact B N 2375416522 1528823808 20 4954373 3188646 j (by decide +kernel)

  have arm0_1 : Evidence B N (49487849+31850496*j) (4954373+3188646*j) := contact B N 49487849 31850496 16 4954373 3188646 j (by decide +kernel)

  have arm0_2 : Evidence B N (5498650+3538944*j) (49487849+31850496*j) := by
    have step := earlier filing12578 donor12579 j member12579 (by decide +kernel)
    have target : 9*parent donor12579 j-1=(49487849+31850496*j) := by dsimp[parent,donor12579];omega
    rw [target] at step
    exact step

  have arm0_3 : Evidence B N (5498650+3538944*j) (6041+3888*j) := contact B N 5498650 3538944 13 6041 3888 j (by decide +kernel)

  have arm0_4 : Evidence B N (6041+3888*j) 1 := interval filing12578 6041 3888 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (21378748697+13759414272*j) (7609915919+4897760256*j) := contact B N 21378748697 13759414272 11 7609915919 4897760256 j (by decide +kernel)

  have arm1_1 : Evidence B N (6764369705+4353564672*j) (7609915919+4897760256*j) := contact B N 6764369705 4353564672 3 7609915919 4897760256 j (by decide +kernel)

  have arm1_2 : Evidence B N (751596634+483729408*j) (6764369705+4353564672*j) := by
    have step := earlier filing12578 donor12577 j member12577 (by decide +kernel)
    have target : 9*parent donor12577 j-1=(6764369705+4353564672*j) := by dsimp[parent,donor12577];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (751596634+483729408*j) (22294676+14348907*j) := contact B N 751596634 483729408 13 22294676 14348907 j (by decide +kernel)

  have arm1_4 : Evidence B N (105693274+68024448*j) (22294676+14348907*j) := contact B N 105693274 68024448 7 22294676 14348907 j (by decide +kernel)

  have arm1_5 : Evidence B N (105693274+68024448*j) (951239465+612220032*j) := by
    have step := earlier filing12578 donor12576 j member12576 (by decide +kernel)
    have target : 9*parent donor12576 j-1=(951239465+612220032*j) := by dsimp[parent,donor12576];omega
    rw [target] at step
    exact step

  have arm1_6 : Evidence B N (2375416457+1528823808*j) (951239465+612220032*j) := contact B N 2375416457 1528823808 14 951239465 612220032 j (by decide +kernel)

  have arm1_7 : Evidence B N (263935162+169869312*j) (2375416457+1528823808*j) := by
    have step := earlier filing12578 donor12575 j member12575 (by decide +kernel)
    have target : 9*parent donor12575 j-1=(2375416457+1528823808*j) := by dsimp[parent,donor12575];omega
    rw [target] at step
    exact step

  have arm1_8 : Evidence B N (263935162+169869312*j) (1739807+1119744*j) := contact B N 263935162 169869312 12 1739807 1119744 j (by decide +kernel)

  have arm1_9 : Evidence B N (773247+497664*j) (1739807+1119744*j) := contact B N 773247 497664 2 1739807 1119744 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨((((arm0_0.join arm0_1.flip).join arm0_2.flip).join arm0_3).join arm0_4),(((((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5).join arm1_6.flip).join arm1_7.flip).join arm1_8).join arm1_9.flip)⟩

def receipts12578 : List Receipt := [
  ⟨186167637,18,9,39,1056699318271,2199023255552,(1187245392007754,2470693585135788)⟩,
  ⟨342399190,18,9,39,1943479517183,2199023255552,(2183579625102230,2470693585135788)⟩,
  ⟨267441807,19,1,33,2024022212607,8796093022208,(199644240318143,867623536069632)⟩,
  ⟨539267828,19,1,33,4081224515583,8796093022208,(402561277690559,867623536069632)⟩,
  ⟨614225211,19,9,41,4648508325887,8796093022208,(3917093534217362,7412080755407364)⟩,
  ⟨1678052359,21,9,44,11288570757119,70368744177664,(10701429894540578,66708726798666276)⟩,
  ⟨2221704401,21,9,44,14945819295743,70368744177664,(14168457712770842,66708726798666276)⟩,
  ⟨3037182464,21,1,36,20431692103679,70368744177664,(2267244561806015,7808611824626688)⟩,
  ⟨3580834506,21,1,36,24088940642303,70368744177664,(2673078636550847,7808611824626688)⟩,
  ⟨7044141971,21,2,37,47387254980607,70368744177664,(7887635708915231,11712917736940032)⟩,
  ⟨24194499487,23,4,42,144676359241727,562949953421312,(60956202679450055,237186584173035648)⟩,
  ⟨25281803571,23,9,47,151178134421503,562949953421312,(161229443668818482,600378541187996484)⟩,
  ⟨26640933676,23,1,39,159305353396223,562949953421312,(19887350426559167,70277506421640192)⟩,
  ⟨72217479974,23,9,47,431840389234687,562949953421312,(460551957308259158,600378541187996484)⟩,
  ⟨72761132016,23,9,47,435091276824575,562949953421312,(464018985126489422,600378541187996484)⟩,
  ⟨73032958037,23,9,47,436716720619519,562949953421312,(465752499035604554,600378541187996484)⟩,
  ⟨73848436100,23,1,39,441593052004351,562949953421312,(55127562156065471,70277506421640192)⟩,
  ⟨74120262121,23,1,39,443218495799295,562949953421312,(55330479193437887,70277506421640192)⟩,
  ⟨108982236897,25,1,42,579274117480447,4503599627370496,(81354803915822783,632497557794761728)⟩,
  ⟨203669067766,25,1,42,1082563753934847,4503599627370496,(152038144412207807,632497557794761728)⟩,
  ⟨226729166936,25,1,42,1205135275458559,4503599627370496,(169252416202216127,632497557794761728)⟩,
  ⟨344476096975,25,1,42,1830996433436671,4503599627370496,(257150028488609471,632497557794761728)⟩,
  ⟨448246543240,25,3,44,2382568280293375,4503599627370496,(752882065973205551,1423119505038213888)⟩,
  ⟨531403324524,25,2,43,2824572155985919,4503599627370496,(595035684217541663,948746336692142592)⟩,
  ⟨815463817131,25,1,42,4334441065349119,4503599627370496,(608740477634182847,632497557794761728)⟩,
  ⟨409114586787,26,1,44,2899426523742207,18014398509481984,(305402402579308223,1897492673384285184)⟩,
  ⟨644608446865,26,1,44,4568389611683839,18014398509481984,(481197627152094911,1897492673384285184)⟩,
  ⟨1115596167021,26,1,44,7906315787567103,18014398509481984,(832788076297668287,1897492673384285184)⟩,
  ⟨1233343097060,26,1,44,8740797331537919,18014398509481984,(920685688584061631,1897492673384285184)⟩,
  ⟨1738920965971,26,1,44,12323866550468607,18014398509481984,(1298097545414647487,1897492673384285184)⟩]

theorem checked12578 : receipts12578.all (checked filing12578)=true := by decide +kernel

theorem original12578 (k : ℕ) (hit : ∃ c ∈ receipts12578, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12578 k) (Nat.size (issuer filing12578 k)) (issuer filing12578 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12578 k)) : Q P (buyer filing12578 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12578 paths12578 c (List.all_eq_true.mp checked12578 c mem) k readout inv live below
#print axioms original12578

end CollatzConjecture.OneFamilyFundedIssuer12578
