import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12330
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12330 : Filing := ⟨505983,497664,5526691210,5435817984⟩

private def donor12331 : RequestRay := ⟨505983,497664,1842230458,1811939328⟩

private theorem member12331 : donor12331 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[0]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor12331 41 (by decide +kernel)

private def donor12332 : RequestRay := ⟨505983,497664,1349290,1327104⟩

private theorem member12332 : donor12332 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[0]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor12332 42 (by decide +kernel)

theorem paths12330 (j : ℕ) : Paths filing12330 j := by
  let B := buyer filing12330 j
  let N := issuer filing12330 j
  have up : 9*B-1=(49740220889+48922361856*j) := by dsimp[B,buyer,filing12330];omega

  have arm0_0 : Evidence B N (5526691210+5435817984*j) (1707695+1679616*j) := contact B N 5526691210 5435817984 18 1707695 1679616 j (by decide +kernel)

  have arm0_1 : Evidence B N (505983+497664*j) (1707695+1679616*j) := contact B N 505983 497664 3 1707695 1679616 j (by decide +kernel)

  have arm1_0 : Evidence B N (49740220889+48922361856*j) (17290412+17006112*j) := contact B N 49740220889 48922361856 21 17290412 17006112 j (by decide +kernel)

  have arm1_1 : Evidence B N (16580074121+16307453952*j) (17290412+17006112*j) := contact B N 16580074121 16307453952 21 17290412 17006112 j (by decide +kernel)

  have arm1_2 : Evidence B N (1842230458+1811939328*j) (16580074121+16307453952*j) := by
    have step := earlier filing12330 donor12331 j member12331 (by decide +kernel)
    have target : 9*parent donor12331 j-1=(16580074121+16307453952*j) := by dsimp[parent,donor12331];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (1842230458+1811939328*j) (12143609+11943936*j) := contact B N 1842230458 1811939328 12 12143609 11943936 j (by decide +kernel)

  have arm1_4 : Evidence B N (1349290+1327104*j) (12143609+11943936*j) := by
    have step := earlier filing12330 donor12332 j member12332 (by decide +kernel)
    have target : 9*parent donor12332 j-1=(12143609+11943936*j) := by dsimp[parent,donor12332];omega
    rw [target] at step
    exact step

  have arm1_5 : Evidence B N (1349290+1327104*j) (15812+15552*j) := contact B N 1349290 1327104 8 15812 15552 j (by decide +kernel)

  have arm1_6 : Evidence B N (15812+15552*j) 1 := interval filing12330 15812 15552 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5).join arm1_6)⟩

def receipts12330 : List Receipt := [
  ⟨269677,13,1,25,5811912703,34359738368,(201313560767,1190155742208)⟩,
  ⟨6634868,15,1,28,127102287871,274877906944,(4952903181503,10711401679872)⟩,
  ⟨13060564,15,9,36,250197508095,274877906944,(83291036796596,91507169819844)⟩,
  ⟨7438080,16,1,30,189985587199,1099511627776,(5552497726655,32134205039616)⟩,
  ⟨12257352,16,9,38,313080807423,1099511627776,(78168719334692,274521509459532)⟩,
  ⟨6233262,18,1,33,141521584127,8796093022208,(4653105908927,289207845356544)⟩,
  ⟨40553560,18,9,41,920738332671,8796093022208,(258621900243428,2470693585135788)⟩,
  ⟨156148028,18,9,41,3545224445951,8796093022208,(995801576264084,2470693585135788)⟩,
  ⟨237422198,18,1,33,5390493810687,8796093022208,(177234721877183,289207845356544)⟩,
  ⟨329539730,18,9,41,7481953615871,8796093022208,(2101571090295068,2470693585135788)⟩,
  ⟨353016666,18,1,33,8014979923967,8796093022208,(263525529861311,289207845356544)⟩,
  ⟨1231713644,20,9,44,24857901268991,70368744177664,(7854997574655956,22236242266222092)⟩,
  ⟨1243452112,20,1,36,25094801850367,70368744177664,(928232028558527,2602870608208896)⟩,
  ⟨1255190580,20,1,36,25331702431743,70368744177664,(936994747966655,2602870608208896)⟩,
  ⟨2590843749,20,1,36,52287265308671,70368744177664,(1934054496012479,2602870608208896)⟩,
  ⟨2862669770,20,1,36,57773138116607,70368744177664,(2136971533384895,2602870608208896)⟩,
  ⟨3111018855,20,9,44,62785209761791,70368744177664,(19839875662324568,22236242266222092)⟩,
  ⟨3122757323,20,1,36,63022110343167,70368744177664,(2331125851349183,2602870608208896)⟩,
  ⟨3134495791,20,1,36,63259010924543,70368744177664,(2339888570757311,2602870608208896)⟩,
  ⟨1249321346,21,1,38,33617669521407,281474976710656,(932613388262591,7808611824626688)⟩,
  ⟨2319017728,21,1,38,62401856667647,281474976710656,(1731137458640063,7808611824626688)⟩,
  ⟨6343584937,21,1,38,170697909338111,281474976710656,(4735460781889727,7808611824626688)⟩,
  ⟨6615410958,21,1,38,178012406415359,281474976710656,(4938377819262143,7808611824626688)⟩,
  ⟨7159063000,21,1,38,192641400569855,281474976710656,(5344211894006975,7808611824626688)⟩]

theorem checked12330 : receipts12330.all (checked filing12330)=true := by decide +kernel

theorem original12330 (k : ℕ) (hit : ∃ c ∈ receipts12330, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12330 k) (Nat.size (issuer filing12330 k)) (issuer filing12330 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12330 k)) : Q P (buyer filing12330 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12330 paths12330 c (List.all_eq_true.mp checked12330 c mem) k readout inv live below
#print axioms original12330

end CollatzConjecture.OneFamilyFundedIssuer12330
