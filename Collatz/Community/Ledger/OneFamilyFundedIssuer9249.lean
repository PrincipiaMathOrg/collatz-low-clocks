import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer9249
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing9249 : Filing := ⟨858907,497664,5936761738,3439853568⟩

private def donor9248 : RequestRay := ⟨858907,497664,32574826,18874368⟩

private theorem member9248 : donor9248 ∈ paperRequests :=
  member numericGroup09 (numericGroup09[0]'(by decide))
    (List.mem_of_getElem? (i:=9) (show verifiedPackedGroups[9]? = some numericGroup09 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor9248 30 (by decide +kernel)

private def donor9250 : RequestRay := ⟨858907,497664,1172693674,679477248⟩

private theorem member9250 : donor9250 ∈ paperRequests :=
  member numericGroup09 (numericGroup09[0]'(by decide))
    (List.mem_of_getElem? (i:=9) (show verifiedPackedGroups[9]? = some numericGroup09 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor9250 32 (by decide +kernel)

theorem paths9249 (j : ℕ) : Paths filing9249 j := by
  let B := buyer filing9249 j
  let N := issuer filing9249 j
  have up : 9*B-1=(53430855641+30958682112*j) := by dsimp[B,buyer,filing9249];omega

  have arm0_0 : Evidence B N (5936761738+3439853568*j) (7337612+4251528*j) := contact B N 5936761738 3439853568 16 7337612 4251528 j (by decide +kernel)

  have arm0_1 : Evidence B N (293173433+169869312*j) (7337612+4251528*j) := contact B N 293173433 169869312 18 7337612 4251528 j (by decide +kernel)

  have arm0_2 : Evidence B N (32574826+18874368*j) (293173433+169869312*j) := by
    have step := earlier filing9249 donor9248 j member9248 (by decide +kernel)
    have target : 9*parent donor9248 j-1=(293173433+169869312*j) := by dsimp[parent,donor9248];omega
    rw [target] at step
    exact step

  have arm0_3 : Evidence B N (32574826+18874368*j) (858907+497664*j) := contact B N 32574826 18874368 10 858907 497664 j (by decide +kernel)

  have arm1_0 : Evidence B N (53430855641+30958682112*j) (198115508+114791256*j) := contact B N 53430855641 30958682112 16 198115508 114791256 j (by decide +kernel)

  have arm1_1 : Evidence B N (10554243065+6115295232*j) (198115508+114791256*j) := contact B N 10554243065 6115295232 20 198115508 114791256 j (by decide +kernel)

  have arm1_2 : Evidence B N (1172693674+679477248*j) (10554243065+6115295232*j) := by
    have step := earlier filing9249 donor9250 j member9250 (by decide +kernel)
    have target : 9*parent donor9250 j-1=(10554243065+6115295232*j) := by dsimp[parent,donor9250];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (1172693674+679477248*j) (15098+8748*j) := contact B N 1172693674 679477248 21 15098 8748 j (by decide +kernel)

  have arm1_4 : Evidence B N (15098+8748*j) 1 := interval filing9249 15098 8748 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(((arm0_0.join arm0_1.flip).join arm0_2.flip).join arm0_3),((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4)⟩

def receipts9249 : List Receipt := [
  ⟨459463,12,0,22,7426547711,8589934592,(228659053339,264479053824)⟩,
  ⟨2029584,14,0,25,29160144895,68719476736,(1010051750683,2380311484416)⟩,
  ⟨2102190,14,1,26,30203314175,68719476736,(1569277714601,3570467226624)⟩,
  ⟨37116791,16,0,28,474023854079,549755813888,(18471691535131,21422803359744)⟩,
  ⟨23571096,17,0,30,401373134847,2199023255552,(11730486778651,64268410079232)⟩,
  ⟨44345699,17,1,31,755127025663,2199023255552,(33103888209065,96402615118848)⟩,
  ⟨77753876,17,0,30,1324007817215,2199023255552,(38695305804571,64268410079232)⟩,
  ⟨78665997,17,4,34,1339539587071,2199023255552,(66064335057983,108452942008704)⟩,
  ⟨92211692,17,2,32,1570198257663,2199023255552,(103253490779390,144603922678272)⟩,
  ⟨125619869,17,0,30,2139079049215,2199023255552,(62516487344923,64268410079232)⟩,
  ⟨135551110,19,0,33,2051724541951,17592186044416,(67458908465947,578415690713088)⟩,
  ⟨163554621,19,2,35,2475590418431,17592186044416,(183139307469566,1301435304104448)⟩,
  ⟨210508493,19,0,33,3186292162559,17592186044416,(104762499519259,578415690713088)⟩,
  ⟨360423259,19,1,34,5455427403775,17592186044416,(269054522438825,867623536069632)⟩,
  ⟨754160535,19,0,33,11415101374463,17592186044416,(375318549349147,578415690713088)⟩,
  ⟨782164046,19,4,37,11838967250943,17592186044416,(656867624592575,976076478078336)⟩,
  ⟨1002509620,19,0,33,15174155108351,17592186044416,(498912948386587,578415690713088)⟩,
  ⟨1025986556,19,0,33,15529505980415,17592186044416,(510596574264091,578415690713088)⟩,
  ⟨742422067,21,0,36,9988823056383,140737488355328,(369476736410395,5205741216417792)⟩,
  ⟨1014248088,21,0,36,13646071595007,140737488355328,(504754761325339,5205741216417792)⟩,
  ⟨1286074109,21,0,36,17303320133631,140737488355328,(640032786240283,5205741216417792)⟩,
  ⟨2373378193,21,0,36,31932314288127,140737488355328,(1181144885900059,5205741216417792)⟩,
  ⟨3153640852,21,0,36,42430258741247,140737488355328,(1569453521828635,5205741216417792)⟩,
  ⟨16586472584,23,0,39,198364960391167,1125899906842624,(8254490292902683,46851670947760128)⟩]

theorem checked9249 : receipts9249.all (checked filing9249)=true := by decide +kernel

theorem original9249 (k : ℕ) (hit : ∃ c ∈ receipts9249, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing9249 k) (Nat.size (issuer filing9249 k)) (issuer filing9249 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing9249 k)) : Q P (buyer filing9249 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing9249 paths9249 c (List.all_eq_true.mp checked9249 c mem) k readout inv live below
#print axioms original9249

end CollatzConjecture.OneFamilyFundedIssuer9249
