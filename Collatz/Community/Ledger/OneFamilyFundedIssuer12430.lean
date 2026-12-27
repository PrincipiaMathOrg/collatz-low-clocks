import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer12430
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing12430 : Filing := ⟨661503,497664,7225384330,5435817984⟩

private def donor12431 : RequestRay := ⟨661503,497664,3048209290,2293235712⟩

private theorem member12431 : donor12431 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[2]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=2) (by decide)) donor12431 13 (by decide +kernel)

private def donor12432 : RequestRay := ⟨661503,497664,1764010,1327104⟩

private theorem member12432 : donor12432 ∈ paperRequests :=
  member numericGroup12 (numericGroup12[2]'(by decide))
    (List.mem_of_getElem? (i:=12) (show verifiedPackedGroups[12]? = some numericGroup12 from rfl))
    (List.getElem_mem (n:=2) (by decide)) donor12432 14 (by decide +kernel)

theorem paths12430 (j : ℕ) : Paths filing12430 j := by
  let B := buyer filing12430 j
  let N := issuer filing12430 j
  have up : 9*B-1=(65028458969+48922361856*j) := by dsimp[B,buyer,filing12430];omega

  have arm0_0 : Evidence B N (7225384330+5435817984*j) (2232575+1679616*j) := contact B N 7225384330 5435817984 18 2232575 1679616 j (by decide +kernel)

  have arm0_1 : Evidence B N (661503+497664*j) (2232575+1679616*j) := contact B N 661503 497664 3 2232575 1679616 j (by decide +kernel)

  have arm1_0 : Evidence B N (65028458969+48922361856*j) (19072820+14348907*j) := contact B N 65028458969 48922361856 26 19072820 14348907 j (by decide +kernel)

  have arm1_1 : Evidence B N (27433883609+20639121408*j) (19072820+14348907*j) := contact B N 27433883609 20639121408 20 19072820 14348907 j (by decide +kernel)

  have arm1_2 : Evidence B N (3048209290+2293235712*j) (27433883609+20639121408*j) := by
    have step := earlier filing12430 donor12431 j member12431 (by decide +kernel)
    have target : 9*parent donor12431 j-1=(27433883609+20639121408*j) := by dsimp[parent,donor12431];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (3048209290+2293235712*j) (26790902+20155392*j) := contact B N 3048209290 2293235712 10 26790902 20155392 j (by decide +kernel)

  have arm1_4 : Evidence B N (15876089+11943936*j) (26790902+20155392*j) := contact B N 15876089 11943936 4 26790902 20155392 j (by decide +kernel)

  have arm1_5 : Evidence B N (1764010+1327104*j) (15876089+11943936*j) := by
    have step := earlier filing12430 donor12432 j member12432 (by decide +kernel)
    have target : 9*parent donor12432 j-1=(15876089+11943936*j) := by dsimp[parent,donor12432];omega
    rw [target] at step
    exact step

  have arm1_6 : Evidence B N (1764010+1327104*j) (20672+15552*j) := contact B N 1764010 1327104 8 20672 15552 j (by decide +kernel)

  have arm1_7 : Evidence B N (20672+15552*j) 1 := interval filing12430 20672 15552 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),(((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5.flip).join arm1_6).join arm1_7)⟩

def receipts12430 : List Receipt := [
  ⟨967193,13,1,25,20844298239,34359738368,(722006697983,1190155742208)⟩,
  ⟨5738061,15,1,28,109922418687,274877906944,(4283440576511,10711401679872)⟩,
  ⟨20890180,16,1,30,533582970879,1099511627776,(15594436801535,32134205039616)⟩,
  ⟨141303920,18,2,34,3208200060927,8796093022208,(158224218084863,433811768034816)⟩,
  ⟨164780856,18,1,33,3741226369023,8796093022208,(123008250872831,289207845356544)⟩,
  ⟨280375324,18,1,33,6365712482303,8796093022208,(209299058856959,289207845356544)⟩,
  ⟨321012409,18,1,33,7288347164671,8796093022208,(239634480261119,289207845356544)⟩,
  ⟨193679473,20,1,36,3908753686527,70368744177664,(144580952868863,2602870608208896)⟩,
  ⟨465505494,20,1,36,9394626494463,70368744177664,(347497990241279,2602870608208896)⟩,
  ⟨725593047,20,1,36,14643598721023,70368744177664,(541652308205567,2602870608208896)⟩,
  ⟨737331515,20,1,36,14880499302399,70368744177664,(550415027613695,2602870608208896)⟩,
  ⟨2333072237,20,1,36,47085034405887,70368744177664,(1741629093623807,2602870608208896)⟩,
  ⟨2344810705,20,1,36,47321934987263,70368744177664,(1750391813031935,2602870608208896)⟩,
  ⟨459636260,21,1,38,12368234938367,281474976710656,(343116630537215,7808611824626688)⟩,
  ⟨731462281,21,1,38,19682732015615,281474976710656,(546033667909631,7808611824626688)⟩,
  ⟨1275114323,21,1,38,34311726170111,281474976710656,(951867742654463,7808611824626688)⟩,
  ⟨5825725872,21,1,38,156762971832319,281474976710656,(4348881061536767,7808611824626688)⟩,
  ⟨6895422254,21,1,38,185547158978559,281474976710656,(5147405131914239,7808611824626688)⟩]

theorem checked12430 : receipts12430.all (checked filing12430)=true := by decide +kernel

theorem original12430 (k : ℕ) (hit : ∃ c ∈ receipts12430, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing12430 k) (Nat.size (issuer filing12430 k)) (issuer filing12430 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing12430 k)) : Q P (buyer filing12430 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing12430 paths12430 c (List.all_eq_true.mp checked12430 c mem) k readout inv live below
#print axioms original12430

end CollatzConjecture.OneFamilyFundedIssuer12430
