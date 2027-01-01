import Collatz.Community.Ledger.OneFamilyTowerSupportCore
import Collatz.Community.Ledger.OneFamilyTowerSupportWindow
import Collatz.Community.Ledger.TriplingPaperPackedTable

/-!
# Sharp three-source support on the deep one-family tower

At a parent 10+144k with 2^23 ∣ 243k+17, the genuine binary-length test on
every original paper request reduces to three source values. The exponent 23
is sharp by the explicit exponent-22 parent in the core. The numerical
verification reuses the proven integer representation of the original list,
which also serves the earlier depth-78 classification.
-/
namespace CollatzConjecture.OneFamilyTowerSupport
open TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingPaperOccupancyCensus
open private rayCheck genuine_ray three_mem from Collatz.Community.Ledger.OneFamilyTowerSupportCore
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

private def rowsOf (p : PackedChunk) := certifiedReader p.count p.start p.bits
private def packedCheck (g : List PackedChunk) := (g.flatMap rowsOf).all rayCheck

private theorem packed00 : packedCheck numericGroup00=true := by decide +kernel
private theorem packed01 : packedCheck numericGroup01=true := by decide +kernel
private theorem packed02 : packedCheck numericGroup02=true := by decide +kernel
private theorem packed03 : packedCheck numericGroup03=true := by decide +kernel
private theorem packed04 : packedCheck numericGroup04=true := by decide +kernel
private theorem packed05 : packedCheck numericGroup05=true := by decide +kernel
private theorem packed06 : packedCheck numericGroup06=true := by decide +kernel
private theorem packed07 : packedCheck numericGroup07=true := by decide +kernel
private theorem packed08 : packedCheck numericGroup08=true := by decide +kernel
private theorem packed09 : packedCheck numericGroup09=true := by decide +kernel
private theorem packed10 : packedCheck numericGroup10=true := by decide +kernel
private theorem packed11 : packedCheck numericGroup11=true := by decide +kernel
private theorem packed12 : packedCheck numericGroup12=true := by decide +kernel
private theorem packed13 : packedCheck numericGroup13=true := by decide +kernel
private theorem packed14 : packedCheck numericGroup14=true := by decide +kernel
private theorem packed15 : packedCheck numericGroup15=true := by decide +kernel
private theorem packed16 : packedCheck numericGroup16=true := by decide +kernel
private theorem packed17 : packedCheck numericGroup17=true := by decide +kernel
private theorem packed18 : packedCheck numericGroup18=true := by decide +kernel


private theorem acceptedRows : paperRequests.all rayCheck=true := by
  have groups : verifiedPackedGroups.all packedCheck=true := by
    change [numericGroup00,numericGroup01,numericGroup02,numericGroup03,numericGroup04,numericGroup05,numericGroup06,numericGroup07,numericGroup08,numericGroup09,numericGroup10,numericGroup11,numericGroup12,numericGroup13,numericGroup14,numericGroup15,numericGroup16,numericGroup17,numericGroup18].all packedCheck=true
    simp only [List.all_cons,List.all_nil,packed00,packed01,packed02,packed03,packed04,packed05,packed06,packed07,packed08,packed09,packed10,packed11,packed12,packed13,packed14,packed15,packed16,packed17,packed18,Bool.true_and]
  have init : initialRequests.all rayCheck=true := by decide +kernel
  apply List.all_eq_true.mpr
  intro r hr
  rw [original_numeric_rows] at hr
  rcases List.mem_append.mp hr with h | h
  · exact List.all_eq_true.mp init r h
  · obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp h
    obtain ⟨g,hg,hc⟩ := List.mem_flatten.mp hc
    have accepted := List.all_eq_true.mp groups g hg
    change (g.flatMap rowsOf).all rayCheck=true at accepted
    exact List.all_eq_true.mp accepted r (List.mem_flatMap.mpr ⟨c,hc,hr⟩)

/-- Every individually live original request is one of the three, regardless
of simultaneous incidence at the same physical parent. -/
theorem retained_ray_mem_three {r : RequestRay} {k t : ℕ}
    (mem : r∈paperRequests) (deep : 2^23 ∣ 243*k+17)
    (incident : parent r t=10+144*k)
    (live : drops (source r t) (Nat.size (source r t)) (source r t)=false) :
    r∈threeRays :=
  genuine_ray (List.all_eq_true.mp acceptedRows r mem) deep incident live

/-- The literal paper membership test on the deep tower reduces to three request rays. -/
theorem sparse_iff_three (k : ℕ) (deep : 2^23 ∣ 243*k+17) :
    S (10+144*k) ↔ sparse Nat.size threeRays (10+144*k)=true := by
  change sparse Nat.size paperRequests (10+144*k)=true ↔ _
  rw [sparse_iff,sparse_iff]
  constructor
  · rintro ⟨r,mem,t,ps,eq,profile,live⟩
    exact ⟨r,retained_ray_mem_three mem deep eq live,t,ps,eq,profile,live⟩
  · rintro ⟨r,mem,t,ps,eq,profile,live⟩
    exact ⟨r,three_mem mem,t,ps,eq,profile,live⟩

private theorem exact_probe (r : RequestRay) (c t : ℕ) (hp : parent r t=c)
    (hs : 0<r.parentStride) (hc : c%144=10) :
    liveRay Nat.size r c=true ↔ drops (source r t) (Nat.size (source r t)) (source r t)=false := by
  have base : r.parentBase ≤ c := by rw [←hp]; unfold parent; omega
  have cofactor : (c-r.parentBase)/r.parentStride=t := by
    rw [←hp]; unfold parent; rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hs]
  have gate : 0<r.parentStride ∧ r.parentBase≤c ∧ c%144=10 := ⟨hs,base,hc⟩
  unfold liveRay
  rw [if_pos gate]
  simp [cofactor,hp]

/-- The three source integers suffice on the literal paper set and its exact
Nat.size stopping horizon. The third quotient is integral at every such k. -/
theorem sparse_iff_three_sources (k : ℕ) (deep : 2^23 ∣ 243*k+17) :
    S (10+144*k) ↔
      (let x := 576*k+39; drops x (Nat.size x) x=false) ∨
      (let x := 486*k+33; drops x (Nat.size x) x=false) ∨
      (let x := (243*k+13)/4; drops x (Nat.size x) x=false) := by
  rw [sparse_iff_three k deep]
  have cur : 243*k+17 ≡ 0 [MOD 8388608] := Nat.modEq_zero_iff_dvd.mpr deep
  have ref : 243*1795093+17 ≡ 0 [MOD 8388608] := by decide
  have congruence : k ≡ 1795093 [MOD 8388608] :=
    (Nat.ModEq.add_right_cancel' 17 (cur.trans ref.symm)).cancel_left_of_coprime (by decide)
  have rem : k%8388608=1795093 := congruence
  obtain ⟨z,rfl⟩ : ∃ z, k=1795093+8388608*z :=
    ⟨k/8388608,by rw [←rem]; exact (Nat.mod_add_div _ _).symm⟩
  let b := 1795093+8388608*z
  have profile : (10+144*b)%144=10 := by omega
  let r0 : RequestRay := ⟨615,576,154,144⟩
  let r1 : RequestRay := ⟨507903,497664,150490,147456⟩
  let r2 : RequestRay := ⟨561151,497664,1330138,1179648⟩
  let t0 := b-1
  let t1 := 1752 + 8192*z
  let t2 := 218 + 1024*z
  have hit0 := exact_probe r0 (10+144*b) t0
    (by dsimp [r0,t0,b,parent]; omega) (by decide) profile
  have hit1 := exact_probe r1 (10+144*b) t1
    (by dsimp [r1,t1,b,parent]; omega) (by decide) profile
  have hit2 := exact_probe r2 (10+144*b) t2
    (by dsimp [r2,t2,b,parent]; omega) (by decide) profile
  have x0 : source r0 t0=576*b+39 := by dsimp [r0,t0,b,source]; omega
  have x1 : source r1 t1=486*b+33 := by dsimp [r1,t1,b,source]; omega
  have x2 : source r2 t2=(243*b+13)/4 := by dsimp [r2,t2,b,source]; omega
  rw [x0] at hit0
  rw [x1] at hit1
  rw [x2] at hit2
  change sparse Nat.size [r0,r1,r2] (10+144*b)=true ↔ _
  unfold sparse
  simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,hit0,hit1,hit2]
  rfl

#print axioms sparse_iff_three_sources

/-- On the actual sparse paper set, a tower of depth d≥23 has secondary
dyadic exponent strictly below 5d+20. Exact factorizations are unnecessary. -/
theorem secondary_exponent_lt {k d w K : ℕ} (hd : 23≤d) (hw : 0<w)
    (row : 243*k+17=2^d*w) (support : S (10+144*k))
    (secondary : 2^K∣3^(d+2)*w-1) : K<5*d+20 := by
  have first : 2^23∣243*k+17 := by
    rw [row]
    exact (Nat.pow_dvd_pow 2 hd).trans (dvd_mul_right _ _)
  exact secondary_exponent_lt_of_three hd hw row ((sparse_iff_three_sources k first).mp support) secondary

#print axioms secondary_exponent_lt

#print axioms retained_ray_mem_three
end CollatzConjecture.OneFamilyTowerSupport
