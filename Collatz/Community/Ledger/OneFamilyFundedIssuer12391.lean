import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12391
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12391 : Filing := ⟨716799,497664,7829364106,5435817984⟩

private def donor12392 : RequestRay := ⟨716799,497664,3303013258,2293235712⟩

private theorem member12392 : donor12392 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[1]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor12392 38 (by decide +kernel)

private def donor12393 : RequestRay := ⟨716799,497664,1911466,1327104⟩

private theorem member12393 : donor12393 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[1]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor12393 39 (by decide +kernel)

theorem paths12391 (j : ℕ) : Paths filing12391 j := by
  let B := buyer filing12391 j
  let N := issuer filing12391 j
  have up : 9*B-1=(70464276953+48922361856*j) := by dsimp[B,buyer,filing12391];omega

  have arm0_0 : Evidence B N (7829364106+5435817984*j) (2419199+1679616*j) := contact B N 7829364106 5435817984 18 2419199 1679616 j (by decide +kernel)

  have arm0_1 : Evidence B N (716799+497664*j) (2419199+1679616*j) := contact B N 716799 497664 3 2419199 1679616 j (by decide +kernel)

  have arm1_0 : Evidence B N (70464276953+48922361856*j) (20667143+14348907*j) := contact B N 70464276953 48922361856 26 20667143 14348907 j (by decide +kernel)

  have arm1_1 : Evidence B N (29727119321+20639121408*j) (20667143+14348907*j) := contact B N 29727119321 20639121408 20 20667143 14348907 j (by decide +kernel)

  have arm1_2 : Evidence B N (3303013258+2293235712*j) (29727119321+20639121408*j) := by
    have step := earlier filing12391 donor12392 j member12392 (by decide +kernel)
    have target : 9*parent donor12392 j-1=(29727119321+20639121408*j) := by dsimp[parent,donor12392];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (3303013258+2293235712*j) (29030390+20155392*j) := contact B N 3303013258 2293235712 10 29030390 20155392 j (by decide +kernel)

  have arm1_4 : Evidence B N (17203193+11943936*j) (29030390+20155392*j) := contact B N 17203193 11943936 4 29030390 20155392 j (by decide +kernel)

  have arm1_5 : Evidence B N (1911466+1327104*j) (17203193+11943936*j) := by
    have step := earlier filing12391 donor12393 j member12393 (by decide +kernel)
    have target : 9*parent donor12393 j-1=(17203193+11943936*j) := by dsimp[parent,donor12393];omega
    rw [target] at step
    exact step

  have arm1_6 : Evidence B N (1911466+1327104*j) (22400+15552*j) := contact B N 1911466 1327104 8 22400 15552 j (by decide +kernel)

  have arm1_7 : Evidence B N (22400+15552*j) 1 := interval filing12391 22400 15552 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),(((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5.flip).join arm1_6).join arm1_7)⟩

def receipts12391 : List Receipt := [
  ⟨84147,11,1,22,2040197119,4294967296,(62816474111,132239526912)⟩,
  ⟨1299974,13,1,25,28016164863,34359738368,(970426466303,1190155742208)⟩,
  ⟨14066659,15,1,28,269470990335,274877906944,(10500705752063,10711401679872)⟩,
  ⟨29218778,16,1,30,746314399743,1099511627776,(21811701977087,32134205039616)⟩,
  ⟨40354837,16,1,30,1030754795519,1099511627776,(30124725476351,32134205039616)⟩,
  ⟨200200844,18,1,33,4545410760703,8796093022208,(149449130317823,289207845356544)⟩,
  ⟨356432397,18,1,33,8092531556351,8796093022208,(266075359706111,289207845356544)⟩,
  ⟨321216993,20,2,37,6482659639295,70368744177664,(359680802222591,3904305912313344)⟩,
  ⟨344693929,20,1,36,6956460802047,70368744177664,(257312640297983,2602870608208896)⟩,
  ⟨616519950,20,1,36,12442333609983,70368744177664,(460229677670399,2602870608208896)⟩,
  ⟨1124956588,20,2,37,22703377481727,70368744177664,(1259663391286271,3904305912313344)⟩,
  ⟨1431998013,20,1,36,28899952033791,70368744177664,(1068980789787647,2602870608208896)⟩,
  ⟨1680347098,20,1,36,33912023678975,70368744177664,(1254372388343807,2602870608208896)⟩,
  ⟨2755912714,20,1,36,55618614329343,70368744177664,(2057277818425343,2602870608208896)⟩,
  ⟨1154302758,21,1,38,31060838580223,281474976710656,(861682392711167,7808611824626688)⟩,
  ⟨1662739396,21,4,41,44742230409215,281474976710656,(4189145543656703,26354064908115072)⟩,
  ⟨1697954800,21,1,38,45689832734719,281474976710656,(1267516467455999,7808611824626688)⟩,
  ⟨3293695522,21,1,38,88629212872703,281474976710656,(2458730533466111,7808611824626688)⟩,
  ⟨6248566349,21,1,38,168141078396927,281474976710656,(4664529786338303,7808611824626688)⟩,
  ⟨9457655495,21,1,38,254493639835647,281474976710656,(7060101997470719,7808611824626688)⟩,
  ⟨14306504618,23,1,41,342195630505983,2251799813685248,(10679748472393727,70277506421640192)⟩]

theorem checked12391 : receipts12391.all (checked filing12391)=true := by decide +kernel

theorem original12391 (k : ℕ) (hit : ∃ c ∈ receipts12391, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12391 k) (Nat.size (issuer filing12391 k)) (issuer filing12391 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12391 k)) : Q P (buyer filing12391 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12391 paths12391 c (List.all_eq_true.mp checked12391 c mem) k readout inv live below
#print axioms original12391

end CollatzConjecture.OneFamilyFundedIssuer12391
