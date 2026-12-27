import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer9260
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing9260 : Filing := ⟨547867,497664,3786853258,3439853568⟩

private def donor9259 : RequestRay := ⟨547867,497664,20778346,18874368⟩

private theorem member9259 : donor9259 ∈ paperRequests :=
  member numericGroup09 (numericGroup09[0]'(by decide))
    (List.mem_of_getElem? (i:=9) (show verifiedPackedGroups[9]? = some numericGroup09 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor9259 41 (by decide +kernel)

private def donor9261 : RequestRay := ⟨547867,497664,748020394,679477248⟩

private theorem member9261 : donor9261 ∈ paperRequests :=
  member numericGroup09 (numericGroup09[0]'(by decide))
    (List.mem_of_getElem? (i:=9) (show verifiedPackedGroups[9]? = some numericGroup09 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor9261 43 (by decide +kernel)

theorem paths9260 (j : ℕ) : Paths filing9260 j := by
  let B := buyer filing9260 j
  let N := issuer filing9260 j
  have up : 9*B-1=(34081679321+30958682112*j) := by dsimp[B,buyer,filing9260];omega

  have arm0_0 : Evidence B N (3786853258+3439853568*j) (4680407+4251528*j) := contact B N 3786853258 3439853568 16 4680407 4251528 j (by decide +kernel)

  have arm0_1 : Evidence B N (187005113+169869312*j) (4680407+4251528*j) := contact B N 187005113 169869312 18 4680407 4251528 j (by decide +kernel)

  have arm0_2 : Evidence B N (20778346+18874368*j) (187005113+169869312*j) := by
    have step := earlier filing9260 donor9259 j member9259 (by decide +kernel)
    have target : 9*parent donor9259 j-1=(187005113+169869312*j) := by dsimp[parent,donor9259];omega
    rw [target] at step
    exact step

  have arm0_3 : Evidence B N (20778346+18874368*j) (547867+497664*j) := contact B N 20778346 18874368 10 547867 497664 j (by decide +kernel)

  have arm1_0 : Evidence B N (34081679321+30958682112*j) (126370973+114791256*j) := contact B N 34081679321 30958682112 16 126370973 114791256 j (by decide +kernel)

  have arm1_1 : Evidence B N (6732183545+6115295232*j) (126370973+114791256*j) := contact B N 6732183545 6115295232 20 126370973 114791256 j (by decide +kernel)

  have arm1_2 : Evidence B N (748020394+679477248*j) (6732183545+6115295232*j) := by
    have step := earlier filing9260 donor9261 j member9261 (by decide +kernel)
    have target : 9*parent donor9261 j-1=(6732183545+6115295232*j) := by dsimp[parent,donor9261];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (748020394+679477248*j) (14446+13122*j) := contact B N 748020394 679477248 22 14446 13122 j (by decide +kernel)

  have arm1_4 : Evidence B N (14446+13122*j) 1 := interval filing9260 14446 13122 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(((arm0_0.join arm0_1.flip).join arm0_2.flip).join arm0_3),((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4)⟩

def receipts9260 : List Receipt := [
  ⟨127313,12,0,22,2057838591,8589934592,(63359644699,264479053824)⟩,
  ⟨3823198,14,0,25,54929948671,68719476736,(1902668557339,2380311484416)⟩,
  ⟨3895804,14,1,26,55973117951,68719476736,(2908202924585,3570467226624)⟩,
  ⟨10212591,16,0,28,130426470399,549755813888,(5082439435291,21422803359744)⟩,
  ⟨12622227,17,0,30,214933700607,2199023255552,(6281628525595,64268410079232)⟩,
  ⟨39713617,17,0,30,676251041791,2199023255552,(19764038038555,64268410079232)⟩,
  ⟨60488220,17,1,31,1030004932607,2199023255552,(45154215098921,96402615118848)⟩,
  ⟨93896397,17,0,30,1598885724159,2199023255552,(46728857064475,64268410079232)⟩,
  ⟨94808518,17,4,34,1614417494015,2199023255552,(79620952809071,108452942008704)⟩,
  ⟨108354213,17,2,32,1845076164607,2199023255552,(121328981114174,144603922678272)⟩,
  ⟨9007773,19,0,33,136343191551,17592186044416,(4482844890139,578415690713088)⟩,
  ⟨280833794,19,0,33,4250747797503,17592186044416,(139760869805083,578415690713088)⟩,
  ⟨308837305,19,2,35,4674613673983,17592186044416,(345818720482622,1301435304104448)⟩,
  ⟨355791177,19,0,33,5385315418111,17592186044416,(177064460858395,578415690713088)⟩,
  ⟨505705943,19,1,34,7654450659327,17592186044416,(377507464447529,867623536069632)⟩,
  ⟨533709454,19,10,43,8078316535807,17592186044416,(1701810519169601,3706040377703682)⟩,
  ⟨899443219,19,0,33,13614124630015,17592186044416,(447620510688283,578415690713088)⟩,
  ⟨927446730,19,4,37,14037990506495,17592186044416,(778877184352367,976076478078336)⟩,
  ⟨1077361496,19,10,43,16307125747711,17592186044416,(3435324428284733,3706040377703682)⟩,
  ⟨1147792304,19,0,33,17373178363903,17592186044416,(571214909725723,578415690713088)⟩,
  ⟨2049966218,21,0,36,27581009100799,140737488355328,(1020194388462619,5205741216417792)⟩,
  ⟨2321792239,21,0,36,31238257639423,140737488355328,(1155472413377563,5205741216417792)⟩,
  ⟨2593618260,21,0,36,34895506178047,140737488355328,(1290750438292507,5205741216417792)⟩,
  ⟨3680922344,21,0,36,49524500332543,140737488355328,(1831862537952283,5205741216417792)⟩,
  ⟨4461185003,21,0,36,60022444785663,140737488355328,(2220171173880859,5205741216417792)⟩,
  ⟨28354369938,23,0,39,339102448746495,1125899906842624,(14110949161372699,46851670947760128)⟩]

theorem checked9260 : receipts9260.all (checked filing9260)=true := by decide +kernel

theorem original9260 (k : ℕ) (hit : ∃ c ∈ receipts9260, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing9260 k) (Nat.size (issuer filing9260 k)) (issuer filing9260 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing9260 k)) : Q P (buyer filing9260 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing9260 paths9260 c (List.all_eq_true.mp checked9260 c mem) k readout inv live below
#print axioms original9260

end CollatzConjecture.OneFamilyFundedIssuer9260
