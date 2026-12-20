import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12397
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12397 : Filing := ⟨633855,497664,6923394442,5435817984⟩

private def donor12398 : RequestRay := ⟨633855,497664,2190605194,1719926784⟩

private theorem member12398 : donor12398 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[1]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor12398 44 (by decide +kernel)

private def donor12399 : RequestRay := ⟨633855,497664,1538532010,1207959552⟩

private theorem member12399 : donor12399 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[1]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor12399 45 (by decide +kernel)

theorem paths12397 (j : ℕ) : Paths filing12397 j := by
  let B := buyer filing12397 j
  let N := issuer filing12397 j
  have up : 9*B-1=(62310549977+48922361856*j) := by dsimp[B,buyer,filing12397];omega

  have arm0_0 : Evidence B N (6923394442+5435817984*j) (2139263+1679616*j) := contact B N 6923394442 5435817984 18 2139263 1679616 j (by decide +kernel)

  have arm0_1 : Evidence B N (633855+497664*j) (2139263+1679616*j) := contact B N 633855 497664 3 2139263 1679616 j (by decide +kernel)

  have arm1_0 : Evidence B N (62310549977+48922361856*j) (14440025+11337408*j) := contact B N 62310549977 48922361856 20 14440025 11337408 j (by decide +kernel)

  have arm1_1 : Evidence B N (2190605194+1719926784*j) (14440025+11337408*j) := contact B N 2190605194 1719926784 12 14440025 11337408 j (by decide +kernel)

  have arm1_2 : Evidence B N (2190605194+1719926784*j) (19715446745+15479341056*j) := by
    have step := earlier filing12397 donor12398 j member12398 (by decide +kernel)
    have target : 9*parent donor12398 j-1=(19715446745+15479341056*j) := by dsimp[parent,donor12398];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (19715446745+15479341056*j) (36551312+28697814*j) := contact B N 19715446745 15479341056 17 36551312 28697814 j (by decide +kernel)

  have arm1_4 : Evidence B N (13846788089+10871635968*j) (36551312+28697814*j) := contact B N 13846788089 10871635968 26 36551312 28697814 j (by decide +kernel)

  have arm1_5 : Evidence B N (1538532010+1207959552*j) (13846788089+10871635968*j) := by
    have step := earlier filing12397 donor12399 j member12399 (by decide +kernel)
    have target : 9*parent donor12399 j-1=(13846788089+10871635968*j) := by dsimp[parent,donor12399];omega
    rw [target] at step
    exact step

  have arm1_6 : Evidence B N (1538532010+1207959552*j) (19808+15552*j) := contact B N 1538532010 1207959552 21 19808 15552 j (by decide +kernel)

  have arm1_7 : Evidence B N (19808+15552*j) 1 := interval filing12397 19808 15552 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),(((((((arm1_0.join arm1_1.flip).join arm1_2).join arm1_3).join arm1_4.flip).join arm1_5.flip).join arm1_6).join arm1_7)⟩

def receipts12397 : List Receipt := [
  ⟨18805,9,1,19,512957439,536870912,(14038808063,14693280768)⟩,
  ⟨1549560,13,1,25,33395064831,34359738368,(1156741292543,1190155742208)⟩,
  ⟨3180186,15,1,28,60921937919,274877906944,(2373997079039,10711401679872)⟩,
  ⟨14316245,15,1,28,274252234751,274877906944,(10687020578303,10711401679872)⟩,
  ⟨7999458,16,2,31,204324470783,1099511627776,(8957346524927,48201307559424)⟩,
  ⟨11906609,16,1,30,304122036223,1099511627776,(8888236942847,32134205039616)⟩,
  ⟨31476394,18,1,33,714648059903,8796093022208,(23497003166207,289207845356544)⟩,
  ⟨204868096,18,1,33,4651377229823,8796093022208,(152933215142399,289207845356544)⟩,
  ⟨303302415,18,1,33,6886254968831,8796093022208,(226414040538623,289207845356544)⟩,
  ⟨343939500,18,1,33,7808889651199,8796093022208,(256749461942783,289207845356544)⟩,
  ⟨366521330,20,2,37,7396971773951,70368744177664,(410410061565695,3904305912313344)⟩,
  ⟨413475202,20,1,36,8344574099455,70368744177664,(308657585342975,2602870608208896)⟩,
  ⟨886696436,20,4,39,17894916227071,70368744177664,(2233964284781759,8784688302705024)⟩,
  ⟨1205476329,20,1,36,24328391360511,70368744177664,(899883258643967,2602870608208896)⟩,
  ⟨1997477456,20,1,36,40312208621567,70368744177664,(1491108931944959,2602870608208896)⟩,
  ⟨384129032,21,1,38,10336430194687,281474976710656,(286750786822655,7808611824626688)⟩,
  ⟨1453825414,21,1,38,39120617340927,281474976710656,(1085274857200127,7808611824626688)⟩,
  ⟨6022044665,21,1,38,162045664165887,281474976710656,(4495432255194623,7808611824626688)⟩,
  ⟨6293870686,21,1,38,169360161243135,281474976710656,(4698349292567039,7808611824626688)⟩,
  ⟨7109348749,21,1,38,191303652474879,281474976710656,(5307100404684287,7808611824626688)⟩,
  ⟨8433263450,21,1,38,226928535535615,281474976710656,(6295397433321983,7808611824626688)⟩,
  ⟨21313639289,23,1,41,509798474842111,2251799813685248,(15910546475632127,70277506421640192)⟩,
  ⟨45461042543,23,1,41,1087377422417919,2251799813685248,(33936486415130111,70277506421640192)⟩]

theorem checked12397 : receipts12397.all (checked filing12397)=true := by decide +kernel

theorem original12397 (k : ℕ) (hit : ∃ c ∈ receipts12397, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12397 k) (Nat.size (issuer filing12397 k)) (issuer filing12397 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12397 k)) : Q P (buyer filing12397 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12397 paths12397 c (List.all_eq_true.mp checked12397 c mem) k readout inv live below
#print axioms original12397

end CollatzConjecture.OneFamilyFundedIssuer12397
