import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12435
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12435 : Filing := ⟨993279,497664,10849262986,5435817984⟩

private def donor12436 : RequestRay := ⟨993279,497664,4577033098,2293235712⟩

private theorem member12436 : donor12436 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[2]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=2) (by decide)) donor12436 18 (by decide +kernel)

private def donor12437 : RequestRay := ⟨993279,497664,2648746,1327104⟩

private theorem member12437 : donor12437 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[2]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=2) (by decide)) donor12437 19 (by decide +kernel)

theorem paths12435 (j : ℕ) : Paths filing12435 j := by
  let B := buyer filing12435 j
  let N := issuer filing12435 j
  have up : 9*B-1=(97643366873+48922361856*j) := by dsimp[B,buyer,filing12435];omega

  have arm0_0 : Evidence B N (10849262986+5435817984*j) (3352319+1679616*j) := contact B N 10849262986 5435817984 18 3352319 1679616 j (by decide +kernel)

  have arm0_1 : Evidence B N (993279+497664*j) (3352319+1679616*j) := contact B N 993279 497664 3 3352319 1679616 j (by decide +kernel)

  have arm1_0 : Evidence B N (97643366873+48922361856*j) (28638758+14348907*j) := contact B N 97643366873 48922361856 26 28638758 14348907 j (by decide +kernel)

  have arm1_1 : Evidence B N (41193297881+20639121408*j) (28638758+14348907*j) := contact B N 41193297881 20639121408 20 28638758 14348907 j (by decide +kernel)

  have arm1_2 : Evidence B N (4577033098+2293235712*j) (41193297881+20639121408*j) := by
    have step := earlier filing12435 donor12436 j member12436 (by decide +kernel)
    have target : 9*parent donor12436 j-1=(41193297881+20639121408*j) := by dsimp[parent,donor12436];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (4577033098+2293235712*j) (40227830+20155392*j) := contact B N 4577033098 2293235712 10 40227830 20155392 j (by decide +kernel)

  have arm1_4 : Evidence B N (23838713+11943936*j) (40227830+20155392*j) := contact B N 23838713 11943936 4 40227830 20155392 j (by decide +kernel)

  have arm1_5 : Evidence B N (2648746+1327104*j) (23838713+11943936*j) := by
    have step := earlier filing12435 donor12437 j member12437 (by decide +kernel)
    have target : 9*parent donor12437 j-1=(23838713+11943936*j) := by dsimp[parent,donor12437];omega
    rw [target] at step
    exact step

  have arm1_6 : Evidence B N (2648746+1327104*j) (31040+15552*j) := contact B N 2648746 1327104 8 31040 15552 j (by decide +kernel)

  have arm1_7 : Evidence B N (31040+15552*j) 1 := interval filing12435 31040 15552 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),(((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5.flip).join arm1_6).join arm1_7)⟩

def receipts12435 : List Receipt := [
  ⟨1490566,13,1,25,32123682815,34359738368,(1112703046655,1190155742208)⟩,
  ⟨12662928,15,1,28,242580127743,274877906944,(9452826590207,10711401679872)⟩,
  ⟨11859716,16,1,30,302924300287,1099511627776,(8853232045055,32134205039616)⟩,
  ⟨38951106,16,1,30,994900312063,1099511627776,(29076846314495,32134205039616)⟩,
  ⟨139795061,18,1,33,3173942558719,8796093022208,(104356455346175,289207845356544)⟩,
  ⟨231912593,18,2,34,5265402363903,8796093022208,(259682736771071,433811768034816)⟩,
  ⟨370983997,18,1,33,8422914785279,8796093022208,(276938071314431,289207845356544)⟩,
  ⟨12462125,20,1,36,251505147903,70368744177664,(9302927953919,2602870608208896)⟩,
  ⟨260811210,20,2,37,5263576793087,70368744177664,(292041789765119,3904305912313344)⟩,
  ⟨284288146,20,1,36,5737377955839,70368744177664,(212219965326335,2602870608208896)⟩,
  ⟨827940188,20,1,36,16709123571711,70368744177664,(618054040071167,2602870608208896)⟩,
  ⟨1891767336,20,1,36,38178813640703,70368744177664,(1412196750744575,2602870608208896)⟩,
  ⟨3464031122,20,4,39,69909547581439,70368744177664,(8727363150542207,8784688302705024)⟩,
  ⟨550244933,21,1,38,14806400630783,281474976710656,(410755642994687,7808611824626688)⟩,
  ⟨1093896975,21,1,38,29435394785279,281474976710656,(816589717739519,7808611824626688)⟩,
  ⟨3233289739,21,1,38,87003769077759,281474976710656,(2413637858494463,7808611824626688)⟩,
  ⟨3776941781,21,1,38,101632763232255,281474976710656,(2819471933239295,7808611824626688)⟩,
  ⟨4285378419,21,2,39,115314155061247,281474976710656,(4798526774639615,11712917736940032)⟩,
  ⟨5916334545,21,1,38,159201137524735,281474976710656,(4416520073994239,7808611824626688)⟩,
  ⟨2698441548,23,1,41,64543711559679,2251799813685248,(2014375823305727,70277506421640192)⟩,
  ⟨3242093590,23,1,41,77547261919231,2251799813685248,(2420209898050559,70277506421640192)⟩,
  ⟨14772143175,23,1,41,353333185347583,2251799813685248,(11027345793054719,70277506421640192)⟩]

theorem checked12435 : receipts12435.all (checked filing12435)=true := by decide +kernel

theorem original12435 (k : ℕ) (hit : ∃ c ∈ receipts12435, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12435 k) (Nat.size (issuer filing12435 k)) (issuer filing12435 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12435 k)) : Q P (buyer filing12435 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12435 paths12435 c (List.all_eq_true.mp checked12435 c mem) k readout inv live below
#print axioms original12435

end CollatzConjecture.OneFamilyFundedIssuer12435
