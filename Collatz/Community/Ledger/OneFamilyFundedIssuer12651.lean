import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12651
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12651 : Filing := ⟨902847,497664,11094192010,6115295232⟩

private def donor12648 : RequestRay := ⟨902847,497664,547861258,301989888⟩

private theorem member12648 : donor12648 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[5]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=5) (by decide)) donor12648 38 (by decide +kernel)

private def donor12649 : RequestRay := ⟨902847,497664,260020090,143327232⟩

private theorem member12649 : donor12649 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[5]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=5) (by decide)) donor12649 39 (by decide +kernel)

private def donor12650 : RequestRay := ⟨902847,497664,2340180874,1289945088⟩

private theorem member12650 : donor12650 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[5]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=5) (by decide)) donor12650 40 (by decide +kernel)

private def donor12652 : RequestRay := ⟨902847,497664,6420250,3538944⟩

private theorem member12652 : donor12652 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[5]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=5) (by decide)) donor12652 42 (by decide +kernel)

theorem paths12651 (j : ℕ) : Paths filing12651 j := by
  let B := buyer filing12651 j
  let N := issuer filing12651 j
  have up : 9*B-1=(99847728089+55037657088*j) := by dsimp[B,buyer,filing12651];omega

  have arm0_0 : Evidence B N (11094192010+6115295232*j) (97507547+53747712*j) := contact B N 11094192010 6115295232 10 97507547 53747712 j (by decide +kernel)

  have arm0_1 : Evidence B N (57782249+31850496*j) (97507547+53747712*j) := contact B N 57782249 31850496 4 97507547 53747712 j (by decide +kernel)

  have arm0_2 : Evidence B N (6420250+3538944*j) (57782249+31850496*j) := by
    have step := earlier filing12651 donor12652 j member12652 (by decide +kernel)
    have target : 9*parent donor12652 j-1=(57782249+31850496*j) := by dsimp[parent,donor12652];omega
    rw [target] at step
    exact step

  have arm0_3 : Evidence B N (6420250+3538944*j) (28214+15552*j) := contact B N 6420250 3538944 11 28214 15552 j (by decide +kernel)

  have arm0_4 : Evidence B N (28214+15552*j) 1 := interval filing12651 28214 15552 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (99847728089+55037657088*j) (11569499+6377292*j) := contact B N 99847728089 55037657088 21 11569499 6377292 j (by decide +kernel)

  have arm1_1 : Evidence B N (2340180874+1289945088*j) (11569499+6377292*j) := contact B N 2340180874 1289945088 14 11569499 6377292 j (by decide +kernel)

  have arm1_2 : Evidence B N (2340180874+1289945088*j) (21061627865+11609505792*j) := by
    have step := earlier filing12651 donor12650 j member12650 (by decide +kernel)
    have target : 9*parent donor12650 j-1=(21061627865+11609505792*j) := by dsimp[parent,donor12650];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (21061627865+11609505792*j) (312376439+172186884*j) := contact B N 21061627865 11609505792 14 312376439 172186884 j (by decide +kernel)

  have arm1_4 : Evidence B N (260020090+143327232*j) (312376439+172186884*j) := contact B N 260020090 143327232 14 312376439 172186884 j (by decide +kernel)

  have arm1_5 : Evidence B N (260020090+143327232*j) (2340180809+1289945088*j) := by
    have step := earlier filing12651 donor12649 j member12649 (by decide +kernel)
    have target : 9*parent donor12649 j-1=(2340180809+1289945088*j) := by dsimp[parent,donor12649];omega
    rw [target] at step
    exact step

  have arm1_6 : Evidence B N (2340180809+1289945088*j) (156188216+86093442*j) := contact B N 2340180809 1289945088 15 156188216 86093442 j (by decide +kernel)

  have arm1_7 : Evidence B N (4930751321+2717908992*j) (156188216+86093442*j) := contact B N 4930751321 2717908992 24 156188216 86093442 j (by decide +kernel)

  have arm1_8 : Evidence B N (547861258+301989888*j) (4930751321+2717908992*j) := by
    have step := earlier filing12651 donor12648 j member12648 (by decide +kernel)
    have target : 9*parent donor12648 j-1=(4930751321+2717908992*j) := by dsimp[parent,donor12648];omega
    rw [target] at step
    exact step

  have arm1_9 : Evidence B N (547861258+301989888*j) (2031407+1119744*j) := contact B N 547861258 301989888 16 2031407 1119744 j (by decide +kernel)

  have arm1_10 : Evidence B N (902847+497664*j) (2031407+1119744*j) := contact B N 902847 497664 2 2031407 1119744 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨((((arm0_0.join arm0_1.flip).join arm0_2.flip).join arm0_3).join arm0_4),((((((((((arm1_0.join arm1_1.flip).join arm1_2).join arm1_3).join arm1_4.flip).join arm1_5).join arm1_6).join arm1_7.flip).join arm1_8.flip).join arm1_9).join arm1_10.flip)⟩

def receipts12651 : List Receipt := [
  ⟨27895,11,8,29,676364287,4294967296,(118604086562,753145430616)⟩,
  ⟨168739,14,1,27,4848779263,137438953472,(125964342815,3570467226624)⟩,
  ⟨1775163,14,1,27,51009486847,137438953472,(1325153433119,3570467226624)⟩,
  ⟨3381587,14,8,34,97170194431,137438953472,(14376919527938,20334926626632)⟩,
  ⟨1008254,16,8,37,25753157631,1099511627776,(4286627825114,183014339639688)⟩,
  ⟨28099644,16,8,37,717729169407,1099511627776,(119466430969034,183014339639688)⟩,
  ⟨124124327,18,1,33,2818150236159,8796093022208,(92658314962463,289207845356544)⟩,
  ⟨158444625,18,8,40,3597366984703,8796093022208,(673631767350002,1647129056757192)⟩,
  ⟨199081710,18,8,40,4520001667071,8796093022208,(846401472065882,1647129056757192)⟩,
  ⟨355313263,18,1,33,8067122462719,8796093022208,(265239930930719,289207845356544)⟩,
  ⟨129546008,19,2,36,3921660608511,35184372088832,(145058367213359,1301435304104448)⟩,
  ⟨153022944,19,1,35,4632362352639,35184372088832,(114231016958495,867623536069632)⟩,
  ⟨326414646,19,1,35,9881334579199,35184372088832,(243667228934687,867623536069632)⟩,
  ⟨574763731,19,8,42,17399442046975,35184372088832,(2443624103443970,4941387170271576)⟩,
  ⟨598240667,19,1,35,18110143791103,35184372088832,(446584266307103,867623536069632)⟩,
  ⟨673198050,19,8,42,20379279032319,35184372088832,(2862120366833402,4941387170271576)⟩,
  ⟨771632369,19,1,35,23359116017663,35184372088832,(576020478283295,867623536069632)⟩,
  ⟨1118415773,19,8,42,33857060470783,35184372088832,(4754975982264146,4941387170271576)⟩,
  ⟨4796199578,21,1,38,129059711352831,281474976710656,(3580343801532959,7808611824626688)⟩,
  ⟨5339851620,21,1,38,143688705507327,281474976710656,(3986177876277791,7808611824626688)⟩,
  ⟨6120114279,21,2,39,164684594413567,281474976710656,(6852961245255983,11712917736940032)⟩,
  ⟨7479244384,21,1,38,201257079799807,281474976710656,(5583226017032735,7808611824626688)⟩,
  ⟨28136928620,23,1,41,673003943755775,2251799813685248,(21004104668469791,70277506421640192)⟩,
  ⟨51197027790,23,1,41,1224575790612479,2251799813685248,(38218376458478111,70277506421640192)⟩,
  ⟨57369791614,23,1,41,1372221415096319,2251799813685248,(42826319962038815,70277506421640192)⟩,
  ⟨74800779002,23,1,41,1789151187828735,2251799813685248,(55838482323231263,70277506421640192)⟩,
  ⟨75072605023,23,1,41,1795652963008511,2251799813685248,(56041399360603679,70277506421640192)⟩,
  ⟨86874480629,23,1,41,2077940661616639,2251799813685248,(64851452292980255,70277506421640192)⟩]

theorem checked12651 : receipts12651.all (checked filing12651)=true := by decide +kernel

theorem original12651 (k : ℕ) (hit : ∃ c ∈ receipts12651, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12651 k) (Nat.size (issuer filing12651 k)) (issuer filing12651 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12651 k)) : Q P (buyer filing12651 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12651 paths12651 c (List.all_eq_true.mp checked12651 c mem) k readout inv live below
#print axioms original12651

end CollatzConjecture.OneFamilyFundedIssuer12651
