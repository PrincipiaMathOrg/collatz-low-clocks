import Collatz.Community.Ledger.OneFamilyTowerSupportCore
import Collatz.Community.Ledger.TriplingPaperPackedTable

namespace CollatzConjecture.MovingCenterFiveBoundary
open TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingPaperOccupancyCensus
open private affineDrop affine_sound from Collatz.Community.Ledger.OneFamilyTowerSupportCore
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

private abbrev M : ℕ := 2^56

private def period (h : ℕ) := M/(Nat.gcd M h)

/-- An inverse proposes the least eligible cofactor. The checker verifies it
against the original congruence. -/
private def root (a h : ℕ) : ℕ :=
  let g := Nat.gcd M h
  let m := period h
  ((-((a/g : ℕ) : ℤ) * Nat.gcdA (h/g) m) % (m : ℤ)).toNat

private def blockOK (a h n s : ℕ) : Bool :=
  let u := root a h
  let m := period h
  let x := n+s*u
  decide (a % (Nat.gcd M h) ≠ 0) ||
    (decide (u < m ∧ (a+h*u)%M=0) &&
     affineDrop x (s*m) x (s*m) (min 64 (Nat.size x)))

private theorem block_sound (a h n s t : ℕ) (deep : M ∣ a+h*t)
    (accepted : blockOK a h n s=true) :
    drops (n+s*t) (Nat.size (n+s*t)) (n+s*t)=true := by
  let u := root a h
  let m := period h
  let x := n+s*u
  let g := Nat.gcd M h
  have ga : g ∣ a := (Nat.dvd_add_iff_left ((Nat.gcd_dvd_right M h).mul_right t)).mpr
    ((Nat.gcd_dvd_left M h).trans deep)
  change (decide (a%g ≠ 0) || (decide (u < m ∧ (a+h*u)%M=0) &&
    affineDrop x (s*m) x (s*m) (min 64 (Nat.size x))))=true at accepted
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at accepted
  obtain ⟨⟨um,hu⟩,checked⟩ := accepted.resolve_left (by simpa only [not_not] using Nat.mod_eq_zero_of_dvd ga)
  have ct : a+h*t ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr deep
  have cu : a+h*u ≡ 0 [MOD M] := by simpa only [Nat.ModEq,Nat.zero_mod] using hu
  have cm : t ≡ u [MOD m] := (Nat.ModEq.add_left_cancel' a (ct.trans cu.symm)).cancel_left_div_gcd (by decide)
  have tm : t%m=u := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt um] using cm
  let z := t/m
  have closed : t = u+m*z := by rw [← tm]; exact (Nat.mod_add_div _ _).symm
  have source : n+s*t = x+(s*m)*z := by dsimp [x]; rw [closed]; ring
  have smaller : x ≤ n+s*t := by omega
  have spent : min 64 (Nat.size x) ≤ Nat.size (n+s*t) :=
    (min_le_right _ _).trans (Nat.size_le_size smaller)
  apply drops_mono _ _ _ _ spent
  rw [source]
  exact affine_sound x (s*m) z _ x (s*m) checked

private def rayCheck (r : RequestRay) : Bool :=
  let b:=(r.parentBase-10)/144
  let h:=r.parentStride/144
  decide (r.parentBase=10+144*b ∧ r.parentStride=144*h) &&
    blockOK b h r.sourceBase r.sourceStride

private theorem unloaded {r : RequestRay} {k t : ℕ} (accepted : rayCheck r=true)
    (deep : M ∣ k) (parentEq : parent r t=10+144*k)
    (survives : drops (source r t) (Nat.size (source r t)) (source r t)=false) : False := by
  let b:=(r.parentBase-10)/144
  let h:=r.parentStride/144
  change (decide (r.parentBase=10+144*b ∧ r.parentStride=144*h) &&
    blockOK b h r.sourceBase r.sourceStride)=true at accepted
  simp only [Bool.and_eq_true,decide_eq_true_eq] at accepted
  obtain ⟨⟨rb,rs⟩,ok⟩ := accepted
  unfold parent at parentEq
  rw [rb,rs,Nat.mul_assoc] at parentEq
  have eqn : k=b+h*t := by omega
  have stopped:=block_sound _ _ _ _ t (eqn ▸ deep) ok
  unfold source at survives
  exact Bool.noConfusion (stopped.symm.trans survives)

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

/-- No original paper request survives on the indicated exact-boundary parent ray. -/
theorem no_live_multiple {k : ℕ} (deep : 2^56 ∣ k) : ¬S (10+144*k) := by
  change ¬sparse Nat.size paperRequests (10+144*k)=true
  rw [sparse_iff]
  rintro ⟨r,mem,t,_,eq,_,live⟩
  exact unloaded (List.all_eq_true.mp acceptedRows r mem) deep eq live

/-- A live original physical parent has its half already separated from five
modulo the weaker depth 59. -/
theorem live_half_separated {B : ℕ} (live : S B) : ¬(B/2 ≡ 5 [MOD 2^59]) := by
  intro near
  let k := B/144
  have profile := sparse_profile live
  have repr : B=10+144*k := by dsimp [k]; omega
  have half : B/2=5+72*k := by omega
  have aligned : 5+72*k ≡ 5 [MOD 2^59] := half ▸ near
  have phase : 72*k ≡ 0 [MOD 2^59] := Nat.ModEq.add_left_cancel' 5
    (show 5+72*k ≡ 5+0 [MOD (2:ℕ)^59] from aligned)
  obtain ⟨v,hv⟩ := Nat.modEq_zero_iff_dvd.mp phase
  have fact : (2:ℕ)^59 = 8*2^56 := by decide +kernel
  have eqn : 8 * (9*k) = 8 * (2^56*v) := by
    rw [←Nat.mul_assoc, ←Nat.mul_assoc, ←fact]
    exact hv
  have dz : (2:ℕ)^56 ∣ 9*k := ⟨v,Nat.eq_of_mul_eq_mul_left (by decide : 0<8) eqn⟩
  have deep := (show Nat.Coprime ((2:ℕ)^56) 9 from
    (by decide : Nat.Coprime 2 9).pow_left 56).dvd_of_dvd_mul_left dz
  exact no_live_multiple deep (repr ▸ live)

/-- The five-centered grade-zero congruence at the physical half-parent cannot
occur at any live member of the literal paper support. -/
theorem five_not_live {k : ℕ} (near : (5+72*k) ≡ 5 [MOD 2^220]) :
    ¬S (10+144*k) := by
  intro live
  apply live_half_separated live
  rw [show (10+144*k)/2=5+72*k by omega]
  exact Nat.ModEq.of_dvd (pow_dvd_pow 2 (by decide : 59≤220)) near

#print axioms five_not_live
end CollatzConjecture.MovingCenterFiveBoundary
