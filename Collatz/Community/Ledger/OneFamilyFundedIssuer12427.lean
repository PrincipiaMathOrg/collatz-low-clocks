import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12427
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12427 : Filing := ⟨910335,497664,9943293322,5435817984⟩

private def donor12428 : RequestRay := ⟨910335,497664,3314431162,1811939328⟩

private theorem member12428 : donor12428 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[2]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=2) (by decide)) donor12428 10 (by decide +kernel)

private def donor12429 : RequestRay := ⟨910335,497664,2427562,1327104⟩

private theorem member12429 : donor12429 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[2]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=2) (by decide)) donor12429 11 (by decide +kernel)

theorem paths12427 (j : ℕ) : Paths filing12427 j := by
  let B := buyer filing12427 j
  let N := issuer filing12427 j
  have up : 9*B-1=(89489639897+48922361856*j) := by dsimp[B,buyer,filing12427];omega

  have arm0_0 : Evidence B N (9943293322+5435817984*j) (3072383+1679616*j) := contact B N 9943293322 5435817984 18 3072383 1679616 j (by decide +kernel)

  have arm0_1 : Evidence B N (910335+497664*j) (3072383+1679616*j) := contact B N 910335 497664 3 3072383 1679616 j (by decide +kernel)

  have arm1_0 : Evidence B N (89489639897+48922361856*j) (31107878+17006112*j) := contact B N 89489639897 48922361856 21 31107878 17006112 j (by decide +kernel)

  have arm1_1 : Evidence B N (29829880457+16307453952*j) (31107878+17006112*j) := contact B N 29829880457 16307453952 21 31107878 17006112 j (by decide +kernel)

  have arm1_2 : Evidence B N (3314431162+1811939328*j) (29829880457+16307453952*j) := by
    have step := earlier filing12427 donor12428 j member12428 (by decide +kernel)
    have target : 9*parent donor12428 j-1=(29829880457+16307453952*j) := by dsimp[parent,donor12428];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (3314431162+1811939328*j) (21848057+11943936*j) := contact B N 3314431162 1811939328 12 21848057 11943936 j (by decide +kernel)

  have arm1_4 : Evidence B N (2427562+1327104*j) (21848057+11943936*j) := by
    have step := earlier filing12427 donor12429 j member12429 (by decide +kernel)
    have target : 9*parent donor12429 j-1=(21848057+11943936*j) := by dsimp[parent,donor12429];omega
    rw [target] at step
    exact step

  have arm1_5 : Evidence B N (2427562+1327104*j) (28448+15552*j) := contact B N 2427562 1327104 8 28448 15552 j (by decide +kernel)

  have arm1_6 : Evidence B N (28448+15552*j) 1 := interval filing12427 28448 15552 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5).join arm1_6)⟩

def receipts12427 : List Receipt := [
  ⟨170031,13,1,25,3664429055,34359738368,(126928826879,1190155742208)⟩,
  ⟨12912514,15,1,28,247361372159,274877906944,(9639141416447,10711401679872)⟩,
  ⟨42413540,16,1,30,1083338784767,1099511627776,(31661539321343,32134205039616)⟩,
  ⟨86665079,18,1,33,1967665971199,8796093022208,(64695136178687,289207845356544)⟩,
  ⟨127302164,18,1,33,2890300653567,8796093022208,(95030557582847,289207845356544)⟩,
  ⟨335014164,18,2,34,7606246572031,8796093022208,(375130102102271,433811768034816)⟩,
  ⟨358491100,18,1,33,8139272880127,8796093022208,(267612173551103,289207845356544)⟩,
  ⟨589680036,20,1,36,11900662317055,70368744177664,(440193789519359,2602870608208896)⟩,
  ⟨601418504,20,1,36,12137562898431,70368744177664,(448956508927487,2602870608208896)⟩,
  ⟨1937071673,20,1,36,39093125775359,70368744177664,(1446016256973311,2602870608208896)⟩,
  ⟨2208897694,20,1,36,44578998583295,70368744177664,(1648933294345727,2602870608208896)⟩,
  ⟨2468985247,20,1,36,49827970809855,70368744177664,(1843087612310015,2602870608208896)⟩,
  ⟨2480723715,20,1,36,50064871391231,70368744177664,(1851850331718143,2602870608208896)⟩,
  ⟨595549270,21,1,38,16025483476991,281474976710656,(444575149223423,7808611824626688)⟩,
  ⟨1665245652,21,1,38,44809670623231,281474976710656,(1243099219600895,7808611824626688)⟩,
  ⟨5689812861,21,1,38,153105723293695,281474976710656,(4247422542850559,7808611824626688)⟩,
  ⟨5961638882,21,1,38,160420220370943,281474976710656,(4450339580222975,7808611824626688)⟩,
  ⟨6505290924,21,1,38,175049214525439,281474976710656,(4856173654967807,7808611824626688)⟩]

theorem checked12427 : receipts12427.all (checked filing12427)=true := by decide +kernel

theorem original12427 (k : ℕ) (hit : ∃ c ∈ receipts12427, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12427 k) (Nat.size (issuer filing12427 k)) (issuer filing12427 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12427 k)) : Q P (buyer filing12427 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12427 paths12427 c (List.all_eq_true.mp checked12427 c mem) k readout inv live below
#print axioms original12427

end CollatzConjecture.OneFamilyFundedIssuer12427
