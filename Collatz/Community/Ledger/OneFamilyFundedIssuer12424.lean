import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12424
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12424 : Filing := ⟨744447,497664,8131353994,5435817984⟩

private def donor12425 : RequestRay := ⟨744447,497664,2710451386,1811939328⟩

private theorem member12425 : donor12425 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[2]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=2) (by decide)) donor12425 7 (by decide +kernel)

private def donor12426 : RequestRay := ⟨744447,497664,1985194,1327104⟩

private theorem member12426 : donor12426 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[2]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=2) (by decide)) donor12426 8 (by decide +kernel)

theorem paths12424 (j : ℕ) : Paths filing12424 j := by
  let B := buyer filing12424 j
  let N := issuer filing12424 j
  have up : 9*B-1=(73182185945+48922361856*j) := by dsimp[B,buyer,filing12424];omega

  have arm0_0 : Evidence B N (8131353994+5435817984*j) (2512511+1679616*j) := contact B N 8131353994 5435817984 18 2512511 1679616 j (by decide +kernel)

  have arm0_1 : Evidence B N (744447+497664*j) (2512511+1679616*j) := contact B N 744447 497664 3 2512511 1679616 j (by decide +kernel)

  have arm1_0 : Evidence B N (73182185945+48922361856*j) (25439174+17006112*j) := contact B N 73182185945 48922361856 21 25439174 17006112 j (by decide +kernel)

  have arm1_1 : Evidence B N (24394062473+16307453952*j) (25439174+17006112*j) := contact B N 24394062473 16307453952 21 25439174 17006112 j (by decide +kernel)

  have arm1_2 : Evidence B N (2710451386+1811939328*j) (24394062473+16307453952*j) := by
    have step := earlier filing12424 donor12425 j member12425 (by decide +kernel)
    have target : 9*parent donor12425 j-1=(24394062473+16307453952*j) := by dsimp[parent,donor12425];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (2710451386+1811939328*j) (17866745+11943936*j) := contact B N 2710451386 1811939328 12 17866745 11943936 j (by decide +kernel)

  have arm1_4 : Evidence B N (1985194+1327104*j) (17866745+11943936*j) := by
    have step := earlier filing12424 donor12426 j member12426 (by decide +kernel)
    have target : 9*parent donor12426 j-1=(17866745+11943936*j) := by dsimp[parent,donor12426];omega
    rw [target] at step
    exact step

  have arm1_5 : Evidence B N (1985194+1327104*j) (23264+15552*j) := contact B N 1985194 1327104 8 23264 15552 j (by decide +kernel)

  have arm1_6 : Evidence B N (23264+15552*j) 1 := interval filing12424 23264 15552 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5).join arm1_6)⟩

def receipts12424 : List Receipt := [
  ⟨693405,13,1,25,14943813631,34359738368,(517625175551,1190155742208)⟩,
  ⟨5488475,15,1,28,105141174271,274877906944,(4097125750271,10711401679872)⟩,
  ⟨17427746,16,1,30,445144498175,1099511627776,(13009743794687,32134205039616)⟩,
  ⟨33383077,16,1,30,852680114175,1099511627776,(24920334564863,32134205039616)⟩,
  ⟨38202349,18,2,34,867355852799,8796093022208,(42776852753663,433811768034816)⟩,
  ⟨177273753,18,1,33,4024868274175,8796093022208,(132334148636159,289207845356544)⟩,
  ⟨333505306,18,1,33,7571989069823,8796093022208,(248960378024447,289207845356544)⟩,
  ⟨148375136,20,1,36,2994441551871,70368744177664,(110761446640127,2602870608208896)⟩,
  ⟨1720638922,20,4,39,34725175492607,70368744177664,(4335018999189695,8784688302705024)⟩,
  ⟨1755854326,20,1,36,35435877236735,70368744177664,(1310738232058367,2602870608208896)⟩,
  ⟨2004203411,20,2,37,40447948881919,70368744177664,(2244194745921791,3904305912313344)⟩,
  ⟨2027680347,20,1,36,40921750044671,70368744177664,(1513655269430783,2602870608208896)⟩,
  ⟨2571332389,20,1,36,51893495660543,70368744177664,(1919489344175615,2602870608208896)⟩,
  ⟨686157944,21,1,38,18463649169407,281474976710656,(512214161680895,7808611824626688)⟩,
  ⟨5780421535,21,1,38,155543888986111,281474976710656,(4315061555308031,7808611824626688)⟩,
  ⟨6324073577,21,1,38,170172883140607,281474976710656,(4720895630052863,7808611824626688)⟩,
  ⟨8463466341,21,1,38,227741257433087,281474976710656,(6317943770807807,7808611824626688)⟩,
  ⟨9007118383,21,1,38,242370251587583,281474976710656,(6723777845552639,7808611824626688)⟩,
  ⟨9515555021,21,2,39,256051643416575,281474976710656,(10654985643109631,11712917736940032)⟩,
  ⟨49770030962,23,1,41,1190443618402303,2251799813685248,(37153129034125823,70277506421640192)⟩,
  ⟨50313683004,23,1,41,1203447168761855,2251799813685248,(37558963108870655,70277506421640192)⟩,
  ⟨61843732589,23,1,41,1479233092190207,2251799813685248,(46166099003874815,70277506421640192)⟩]

theorem checked12424 : receipts12424.all (checked filing12424)=true := by decide +kernel

theorem original12424 (k : ℕ) (hit : ∃ c ∈ receipts12424, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12424 k) (Nat.size (issuer filing12424 k)) (issuer filing12424 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12424 k)) : Q P (buyer filing12424 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12424 paths12424 c (List.all_eq_true.mp checked12424 c mem) k readout inv live below
#print axioms original12424

end CollatzConjecture.OneFamilyFundedIssuer12424
