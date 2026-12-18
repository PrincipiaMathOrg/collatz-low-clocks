import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer9265
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing9265 : Filing := ⟨796699,497664,5506780042,3439853568⟩

private def donor9264 : RequestRay := ⟨796699,497664,30215530,18874368⟩

private theorem member9264 : donor9264 ∈ paperRequests :=
  member numericGroup09 (numericGroup09[0]'(by decide))
    (List.mem_of_getElem? (i:=9) (show verifiedPackedGroups[9]? = some numericGroup09 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor9264 46 (by decide +kernel)

private def donor9266 : RequestRay := ⟨796699,497664,1087759018,679477248⟩

private theorem member9266 : donor9266 ∈ paperRequests :=
  member numericGroup09 (numericGroup09[0]'(by decide))
    (List.mem_of_getElem? (i:=9) (show verifiedPackedGroups[9]? = some numericGroup09 from rfl))
    (List.getElem_mem (n:=0) (by decide)) donor9266 48 (by decide +kernel)

theorem paths9265 (j : ℕ) : Paths filing9265 j := by
  let B := buyer filing9265 j
  let N := issuer filing9265 j
  have up : 9*B-1=(49561020377+30958682112*j) := by dsimp[B,buyer,filing9265];omega

  have arm0_0 : Evidence B N (5506780042+3439853568*j) (6806171+4251528*j) := contact B N 5506780042 3439853568 16 6806171 4251528 j (by decide +kernel)

  have arm0_1 : Evidence B N (271939769+169869312*j) (6806171+4251528*j) := contact B N 271939769 169869312 18 6806171 4251528 j (by decide +kernel)

  have arm0_2 : Evidence B N (30215530+18874368*j) (271939769+169869312*j) := by
    have step := earlier filing9265 donor9264 j member9264 (by decide +kernel)
    have target : 9*parent donor9264 j-1=(271939769+169869312*j) := by dsimp[parent,donor9264];omega
    rw [target] at step
    exact step

  have arm0_3 : Evidence B N (30215530+18874368*j) (796699+497664*j) := contact B N 30215530 18874368 10 796699 497664 j (by decide +kernel)

  have arm1_0 : Evidence B N (49561020377+30958682112*j) (183766601+114791256*j) := contact B N 49561020377 30958682112 16 183766601 114791256 j (by decide +kernel)

  have arm1_1 : Evidence B N (9789831161+6115295232*j) (183766601+114791256*j) := contact B N 9789831161 6115295232 20 183766601 114791256 j (by decide +kernel)

  have arm1_2 : Evidence B N (1087759018+679477248*j) (9789831161+6115295232*j) := by
    have step := earlier filing9265 donor9266 j member9266 (by decide +kernel)
    have target : 9*parent donor9266 j-1=(9789831161+6115295232*j) := by dsimp[parent,donor9266];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (1087759018+679477248*j) (21007+13122*j) := contact B N 1087759018 679477248 22 21007 13122 j (by decide +kernel)

  have arm1_4 : Evidence B N (21007+13122*j) 1 := interval filing9265 21007 13122 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(((arm0_0.join arm0_1.flip).join arm0_2.flip).join arm0_3),((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4)⟩

def receipts9265 : List Receipt := [
  ⟨393033,12,0,22,6352805887,8589934592,(195599171611,264479053824)⟩,
  ⟨1431713,14,0,25,20570210303,68719476736,(712512815131,2380311484416)⟩,
  ⟨1504319,14,1,26,21613379583,68719476736,(1122969311273,3570467226624)⟩,
  ⟨31735951,16,0,28,405304377343,549755813888,(15793841115163,21422803359744)⟩,
  ⟨29326315,17,0,30,499374096383,2199023255552,(14594652024859,64268410079232)⟩,
  ⟨30238436,17,4,34,514905866239,2199023255552,(25394481804719,108452942008704)⟩,
  ⟨43784131,17,2,32,745564536831,2199023255552,(49027019775038,144603922678272)⟩,
  ⟨77192308,17,0,30,1314445328383,2199023255552,(38415833565211,64268410079232)⟩,
  ⟨104283698,17,0,30,1775762669567,2199023255552,(51898243078171,64268410079232)⟩,
  ⟨125058301,17,1,31,2129516560383,2199023255552,(93355522658345,96402615118848)⟩,
  ⟨318312485,19,0,33,4818031607807,17592186044416,(158412665331739,578415690713088)⟩,
  ⟨346315996,19,4,37,5241897484287,17592186044416,(290838945313199,976076478078336)⟩,
  ⟨496230762,19,10,43,7511032725503,17592186044416,(1582304239432892,3706040377703682)⟩,
  ⟨566661570,19,0,33,8577085341695,17592186044416,(282007064369179,578415690713088)⟩,
  ⟨590138506,19,0,33,8932436213759,17592186044416,(293690690246683,578415690713088)⟩,
  ⟨861964527,19,0,33,13046840819711,17592186044416,(428968715161627,578415690713088)⟩,
  ⟨889968038,19,2,35,13470706696191,17592186044416,(996536372534846,1301435304104448)⟩,
  ⟨936921910,19,0,33,14181408440319,17592186044416,(466272306214939,578415690713088)⟩,
  ⟨1086836676,19,1,34,16450543681535,17592186044416,(811319232482345,867623536069632)⟩,
  ⟨1114840187,19,10,43,16874409558015,17592186044416,(3554830708021442,3706040377703682)⟩,
  ⟨7280142819,21,0,36,97949753278463,140737488355328,(3623064996671515,5205741216417792)⟩,
  ⟨7551968840,21,0,36,101607001817087,140737488355328,(3758343021586459,5205741216417792)⟩,
  ⟨7823794861,21,0,36,105264250355711,140737488355328,(3893621046501403,5205741216417792)⟩,
  ⟨8911098945,21,0,36,119893244510207,140737488355328,(4434733146161179,5205741216417792)⟩,
  ⟨9691361604,21,0,36,130391188963327,140737488355328,(4823041782089755,5205741216417792)⟩,
  ⟨75425959351,23,0,39,902052402167807,1125899906842624,(37536784635252763,46851670947760128)⟩]

theorem checked9265 : receipts9265.all (checked filing9265)=true := by decide +kernel

theorem original9265 (k : ℕ) (hit : ∃ c ∈ receipts9265, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing9265 k) (Nat.size (issuer filing9265 k)) (issuer filing9265 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing9265 k)) : Q P (buyer filing9265 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing9265 paths9265 c (List.all_eq_true.mp checked9265 c mem) k readout inv live below
#print axioms original9265

end CollatzConjecture.OneFamilyFundedIssuer9265
