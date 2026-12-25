import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12502
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12502 : Filing := ⟨984063,497664,3582867466,1811939328⟩

private def donor12503 : RequestRay := ⟨984063,497664,2015362954,1019215872⟩

private theorem member12503 : donor12503 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[3]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=3) (by decide)) donor12503 21 (by decide +kernel)

private def donor12504 : RequestRay := ⟨984063,497664,503840746,254803968⟩

private theorem member12504 : donor12504 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[3]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=3) (by decide)) donor12504 22 (by decide +kernel)

private def donor12505 : RequestRay := ⟨984063,497664,223929226,113246208⟩

private theorem member12505 : donor12505 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[3]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=3) (by decide)) donor12505 23 (by decide +kernel)

theorem paths12502 (j : ℕ) : Paths filing12502 j := by
  let B := buyer filing12502 j
  let N := issuer filing12502 j
  have up : 9*B-1=(32245807193+16307453952*j) := by dsimp[B,buyer,filing12502];omega

  have arm0_0 : Evidence B N (3582867466+1811939328*j) (377880554+191102976*j) := contact B N 3582867466 1811939328 8 377880554 191102976 j (by decide +kernel)

  have arm0_1 : Evidence B N (2015362954+1019215872*j) (377880554+191102976*j) := contact B N 2015362954 1019215872 4 377880554 191102976 j (by decide +kernel)

  have arm0_2 : Evidence B N (2015362954+1019215872*j) (18138266585+9172942848*j) := by
    have step := earlier filing12502 donor12503 j member12503 (by decide +kernel)
    have target : 9*parent donor12503 j-1=(18138266585+9172942848*j) := by dsimp[parent,donor12503];omega
    rw [target] at step
    exact step

  have arm0_3 : Evidence B N (18138266585+9172942848*j) (170238260+86093442*j) := contact B N 18138266585 9172942848 21 170238260 86093442 j (by decide +kernel)

  have arm0_4 : Evidence B N (4534566713+2293235712*j) (170238260+86093442*j) := contact B N 4534566713 2293235712 19 170238260 86093442 j (by decide +kernel)

  have arm0_5 : Evidence B N (503840746+254803968*j) (4534566713+2293235712*j) := by
    have step := earlier filing12502 donor12504 j member12504 (by decide +kernel)
    have target : 9*parent donor12504 j-1=(4534566713+2293235712*j) := by dsimp[parent,donor12504];omega
    rw [target] at step
    exact step

  have arm0_6 : Evidence B N (503840746+254803968*j) (53139455+26873856*j) := contact B N 503840746 254803968 8 53139455 26873856 j (by decide +kernel)

  have arm0_7 : Evidence B N (2015363033+1019215872*j) (53139455+26873856*j) := contact B N 2015363033 1019215872 10 53139455 26873856 j (by decide +kernel)

  have arm0_8 : Evidence B N (223929226+113246208*j) (2015363033+1019215872*j) := by
    have step := earlier filing12502 donor12505 j member12505 (by decide +kernel)
    have target : 9*parent donor12505 j-1=(2015363033+1019215872*j) := by dsimp[parent,donor12505];omega
    rw [target] at step
    exact step

  have arm0_9 : Evidence B N (223929226+113246208*j) (15376+7776*j) := contact B N 223929226 113246208 17 15376 7776 j (by decide +kernel)

  have arm0_10 : Evidence B N (15376+7776*j) 1 := interval filing12502 15376 7776 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (32245807193+16307453952*j) (16813655+8503056*j) := contact B N 32245807193 16307453952 22 16813655 8503056 j (by decide +kernel)

  have arm1_1 : Evidence B N (984063+497664*j) (16813655+8503056*j) := contact B N 984063 497664 7 16813655 8503056 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨((((((((((arm0_0.join arm0_1.flip).join arm0_2).join arm0_3).join arm0_4.flip).join arm0_5.flip).join arm0_6).join arm0_7.flip).join arm0_8.flip).join arm0_9).join arm0_10),(arm1_0.join arm1_1.flip)⟩

def receipts12502 : List Receipt := [
  ⟨73988900,17,1,30,629948547071,1099511627776,(55232419370495,96402615118848)⟩,
  ⟨345814921,19,1,33,2617156567039,8796093022208,(258149456742911,867623536069632)⟩,
  ⟨6405471341,21,2,37,43090798706687,70368744177664,(7172488103470847,11712917736940032)⟩,
  ⟨7764601446,21,1,36,52233920053247,70368744177664,(5796243922509311,7808611824626688)⟩,
  ⟨8036427467,21,1,36,54062544322559,70368744177664,(5999160959881727,7808611824626688)⟩,
  ⟨259119070,22,1,38,2324189675519,281474976710656,(193431350754815,23425835473880064)⟩,
  ⟨15541909843,22,1,38,139404429492223,281474976710656,(11601973531636223,23425835473880064)⟩,
  ⟨15813735864,22,1,38,141842595184639,281474976710656,(11804890569008639,23425835473880064)⟩,
  ⟨29193744490,22,3,40,261855675154431,281474976710656,(49034280348637055,52708129816230144)⟩,
  ⟨58724845058,24,1,41,468210927271935,2251799813685248,(43837861937892863,210832519264920576)⟩,
  ⟨80969466165,24,2,42,645566434377727,2251799813685248,(90665073923675903,316248778897380864)⟩,
  ⟨82600422291,24,1,41,658569984737279,2251799813685248,(61660884840018431,210832519264920576)⟩,
  ⟨129536098694,24,1,41,1032786324488191,2251799813685248,(96698179532152319,210832519264920576)⟩,
  ⟨176471775097,24,1,41,1407002664239103,2251799813685248,(131735474224286207,210832519264920576)⟩,
  ⟨234937501085,24,1,41,1873147645132799,2251799813685248,(175379904811424255,210832519264920576)⟩,
  ⟨245652072607,24,2,42,1958574511095807,2251799813685248,(275067434391466751,316248778897380864)⟩,
  ⟨641286731429,26,1,44,4544848359063551,18014398509481984,(478717979866298879,1897492673384285184)⟩,
  ⟨994527521546,26,1,44,7048292990975999,18014398509481984,(742410816725478911,1897492673384285184)⟩,
  ⟨1112274451585,26,1,44,7882774534946815,18014398509481984,(830308429011872255,1897492673384285184)⟩,
  ⟨1230021381624,26,1,44,8717256078917631,18014398509481984,(918206041298265599,1897492673384285184)⟩,
  ⟨1853346180574,26,1,44,13134806841819135,18014398509481984,(1383515510415244799,1897492673384285184)⟩,
  ⟨2324333900730,26,1,44,16472733017702399,18014398509481984,(1735105959560818175,1897492673384285184)⟩]

theorem checked12502 : receipts12502.all (checked filing12502)=true := by decide +kernel

theorem original12502 (k : ℕ) (hit : ∃ c ∈ receipts12502, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12502 k) (Nat.size (issuer filing12502 k)) (issuer filing12502 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12502 k)) : Q P (buyer filing12502 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12502 paths12502 c (List.all_eq_true.mp checked12502 c mem) k readout inv live below
#print axioms original12502

end CollatzConjecture.OneFamilyFundedIssuer12502
