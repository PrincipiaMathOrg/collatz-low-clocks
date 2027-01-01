import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12794
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12794 : Filing := ⟨925887,497664,10113162634,5435817984⟩

private def donor12795 : RequestRay := ⟨925887,497664,3371054266,1811939328⟩

private theorem member12795 : donor12795 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[7]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=7) (by decide)) donor12795 57 (by decide +kernel)

private def donor12796 : RequestRay := ⟨925887,497664,2469034,1327104⟩

private theorem member12796 : donor12796 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[7]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=7) (by decide)) donor12796 58 (by decide +kernel)

theorem paths12794 (j : ℕ) : Paths filing12794 j := by
  let B := buyer filing12794 j
  let N := issuer filing12794 j
  have up : 9*B-1=(91018463705+48922361856*j) := by dsimp[B,buyer,filing12794];omega

  have arm0_0 : Evidence B N (10113162634+5435817984*j) (3124871+1679616*j) := contact B N 10113162634 5435817984 18 3124871 1679616 j (by decide +kernel)

  have arm0_1 : Evidence B N (925887+497664*j) (3124871+1679616*j) := contact B N 925887 497664 3 3124871 1679616 j (by decide +kernel)

  have arm1_0 : Evidence B N (91018463705+48922361856*j) (31639319+17006112*j) := contact B N 91018463705 48922361856 21 31639319 17006112 j (by decide +kernel)

  have arm1_1 : Evidence B N (30339488393+16307453952*j) (31639319+17006112*j) := contact B N 30339488393 16307453952 21 31639319 17006112 j (by decide +kernel)

  have arm1_2 : Evidence B N (3371054266+1811939328*j) (30339488393+16307453952*j) := by
    have step := earlier filing12794 donor12795 j member12795 (by decide +kernel)
    have target : 9*parent donor12795 j-1=(30339488393+16307453952*j) := by dsimp[parent,donor12795];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (3371054266+1811939328*j) (22221305+11943936*j) := contact B N 3371054266 1811939328 12 22221305 11943936 j (by decide +kernel)

  have arm1_4 : Evidence B N (2469034+1327104*j) (22221305+11943936*j) := by
    have step := earlier filing12794 donor12796 j member12796 (by decide +kernel)
    have target : 9*parent donor12796 j-1=(22221305+11943936*j) := by dsimp[parent,donor12796];omega
    rw [target] at step
    exact step

  have arm1_5 : Evidence B N (2469034+1327104*j) (28934+15552*j) := contact B N 2469034 1327104 8 28934 15552 j (by decide +kernel)

  have arm1_6 : Evidence B N (28934+15552*j) 1 := interval filing12794 28934 15552 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5).join arm1_6)⟩

def receipts12794 : List Receipt := [
  ⟨1515241,13,1,25,32655458303,34359738368,(1131122734367,1190155742208)⟩,
  ⟨6334513,15,8,35,121348489215,274877906944,(26931367295696,61004779879896)⟩,
  ⟨14257724,15,1,28,273131175935,274877906944,(10643335323935,10711401679872)⟩,
  ⟨712029,16,1,30,18186895359,1099511627776,(531528189215,32134205039616)⟩,
  ⟨5531301,16,8,37,141282115583,1099511627776,(23516488987760,183014339639688)⟩,
  ⟨1916847,18,1,33,43520622591,8796093022208,(1430920006943,289207845356544)⟩,
  ⟨42553932,18,1,33,966155304959,8796093022208,(31766341411103,289207845356544)⟩,
  ⟨76874230,18,8,40,1745372053503,8796093022208,(326832949233272,1647129056757192)⟩,
  ⟨192468698,18,8,40,4369858166783,8796093022208,(818286066580376,1647129056757192)⟩,
  ⟨273742868,18,1,33,6215127531519,8796093022208,(204347957379359,289207845356544)⟩,
  ⟨365860400,18,8,40,8306587336703,8796093022208,(1555465742601032,1647129056757192)⟩,
  ⟨302641485,20,1,36,6107776942079,70368744177664,(225920659375391,2602870608208896)⟩,
  ⟨574467506,20,1,36,11593649750015,70368744177664,(428837696747807,2602870608208896)⟩,
  ⟨822816591,20,8,43,16605721395199,70368744177664,(3498227783410880,14824161510814728)⟩,
  ⟨834555059,20,1,36,16842621976575,70368744177664,(622992014712095,2602870608208896)⟩,
  ⟨846293527,20,1,36,17079522557951,70368744177664,(631754734120223,2602870608208896)⟩,
  ⟨2430295781,20,8,43,49047157080063,70368744177664,(10332470569113200,14824161510814728)⟩,
  ⟨2442034249,20,1,36,49284057661439,70368744177664,(1822968800130335,2602870608208896)⟩,
  ⟨2453772717,20,1,36,49520958242815,70368744177664,(1831731519538463,2602870608208896)⟩,
  ⟨30815464,21,1,38,829205512191,281474976710656,(23003622002975,7808611824626688)⟩,
  ⟨4055382673,21,1,38,109125258182655,281474976710656,(3027326945252639,7808611824626688)⟩,
  ⟨4327208694,21,1,38,116439755259903,281474976710656,(3230243982625055,7808611824626688)⟩,
  ⟨4870860736,21,1,38,131068749414399,281474976710656,(3636078057369887,7808611824626688)⟩,
  ⟨9421472285,21,1,38,253519995076607,281474976710656,(7033091376252191,7808611824626688)⟩]

theorem checked12794 : receipts12794.all (checked filing12794)=true := by decide +kernel

theorem original12794 (k : ℕ) (hit : ∃ c ∈ receipts12794, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12794 k) (Nat.size (issuer filing12794 k)) (issuer filing12794 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12794 k)) : Q P (buyer filing12794 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12794 paths12794 c (List.all_eq_true.mp checked12794 c mem) k readout inv live below
#print axioms original12794

end CollatzConjecture.OneFamilyFundedIssuer12794
