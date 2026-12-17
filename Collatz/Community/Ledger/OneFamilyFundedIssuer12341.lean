import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12341
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12341 : Filing := ⟨754815,497664,8244600202,5435817984⟩

private def donor12342 : RequestRay := ⟨754815,497664,2748200122,1811939328⟩

private theorem member12342 : donor12342 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[0]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor12342 52 (by decide +kernel)

private def donor12343 : RequestRay := ⟨754815,497664,2012842,1327104⟩

private theorem member12343 : donor12343 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[0]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor12343 53 (by decide +kernel)

theorem paths12341 (j : ℕ) : Paths filing12341 j := by
  let B := buyer filing12341 j
  let N := issuer filing12341 j
  have up : 9*B-1=(74201401817+48922361856*j) := by dsimp[B,buyer,filing12341];omega

  have arm0_0 : Evidence B N (8244600202+5435817984*j) (2547503+1679616*j) := contact B N 8244600202 5435817984 18 2547503 1679616 j (by decide +kernel)

  have arm0_1 : Evidence B N (754815+497664*j) (2547503+1679616*j) := contact B N 754815 497664 3 2547503 1679616 j (by decide +kernel)

  have arm1_0 : Evidence B N (74201401817+48922361856*j) (25793468+17006112*j) := contact B N 74201401817 48922361856 21 25793468 17006112 j (by decide +kernel)

  have arm1_1 : Evidence B N (24733801097+16307453952*j) (25793468+17006112*j) := contact B N 24733801097 16307453952 21 25793468 17006112 j (by decide +kernel)

  have arm1_2 : Evidence B N (2748200122+1811939328*j) (24733801097+16307453952*j) := by
    have step := earlier filing12341 donor12342 j member12342 (by decide +kernel)
    have target : 9*parent donor12342 j-1=(24733801097+16307453952*j) := by dsimp[parent,donor12342];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (2748200122+1811939328*j) (18115577+11943936*j) := contact B N 2748200122 1811939328 12 18115577 11943936 j (by decide +kernel)

  have arm1_4 : Evidence B N (2012842+1327104*j) (18115577+11943936*j) := by
    have step := earlier filing12341 donor12343 j member12343 (by decide +kernel)
    have target : 9*parent donor12343 j-1=(18115577+11943936*j) := by dsimp[parent,donor12343];omega
    rw [target] at step
    exact step

  have arm1_5 : Evidence B N (2012842+1327104*j) (23588+15552*j) := contact B N 2012842 1327104 8 23588 15552 j (by decide +kernel)

  have arm1_6 : Evidence B N (23588+15552*j) 1 := interval filing12341 23588 15552 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5).join arm1_6)⟩

def receipts12341 : List Receipt := [
  ⟨1066838,13,1,25,22991781887,34359738368,(796391431871,1190155742208)⟩,
  ⟨5886110,15,9,36,112758554623,274877906944,(37537451886674,91507169819844)⟩,
  ⟨13809321,15,1,28,264541241343,274877906944,(10308604021439,10711401679872)⟩,
  ⟨28961440,16,1,30,739741401087,1099511627776,(21619600246463,32134205039616)⟩,
  ⟨33780712,16,9,38,862836621311,1099511627776,(215429474064458,274521509459532)⟩,
  ⟨43711953,18,1,33,992447299583,8796093022208,(32630799198911,289207845356544)⟩,
  ⟨135829485,18,9,41,3083907104767,8796093022208,(866224297727174,2470693585135788)⟩,
  ⟨159306421,18,1,33,3616933412863,8796093022208,(118921607183039,289207845356544)⟩,
  ⟨199943506,18,1,33,4539568095231,8796093022208,(149257028587199,289207845356544)⟩,
  ⟨234263804,18,9,41,5318784843775,8796093022208,(1493968692811322,2470693585135788)⟩,
  ⟨349858272,18,9,41,7943270957055,8796093022208,(2231148368831978,2470693585135788)⟩,
  ⟨847451548,20,1,36,17102893219839,70368744177664,(632619191908031,2602870608208896)⟩,
  ⟨1119277569,20,1,36,22588766027775,70368744177664,(835536229280447,2602870608208896)⟩,
  ⟨1367626654,20,9,44,27600837672959,70368744177664,(8721754529213522,22236242266222092)⟩,
  ⟨1379365122,20,1,36,27837738254335,70368744177664,(1029690547244735,2602870608208896)⟩,
  ⟨1391103590,20,1,36,28074638835711,70368744177664,(1038453266652863,2602870608208896)⟩,
  ⟨2975105844,20,9,44,60042273357823,70368744177664,(18973118707767002,22236242266222092)⟩,
  ⟨2986844312,20,1,36,60279173939199,70368744177664,(2229667332662975,2602870608208896)⟩,
  ⟨2998582780,20,1,36,60516074520575,70368744177664,(2238430052071103,2602870608208896)⟩,
  ⟨1113408335,21,1,38,29960420982783,281474976710656,(831154869576383,7808611824626688)⟩,
  ⟨1385234356,21,1,38,37274918060031,281474976710656,(1034071906948799,7808611824626688)⟩,
  ⟨1928886398,21,1,38,51903912214527,281474976710656,(1439905981693631,7808611824626688)⟩,
  ⟨6479497947,21,1,38,174355157876735,281474976710656,(4836919300575935,7808611824626688)⟩,
  ⟨7549194329,21,1,38,203139345022975,281474976710656,(5635443370953407,7808611824626688)⟩]

theorem checked12341 : receipts12341.all (checked filing12341)=true := by decide +kernel

theorem original12341 (k : ℕ) (hit : ∃ c ∈ receipts12341, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12341 k) (Nat.size (issuer filing12341 k)) (issuer filing12341 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12341 k)) : Q P (buyer filing12341 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12341 paths12341 c (List.all_eq_true.mp checked12341 c mem) k readout inv live below
#print axioms original12341

end CollatzConjecture.OneFamilyFundedIssuer12341
