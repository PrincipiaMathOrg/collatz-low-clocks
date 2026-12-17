import Collatz.Community.Ledger.OriginalSharedTowerRankTable
import Collatz.Community.Ledger.OriginalFourthSharedTowerReduction
import Collatz.Community.Ledger.TauRankReduction

/-! # One source-rank induction step at varying binary and ternary depth

The larger of the two incoming tower partners is below every compatible
paper source. The bound compares affine coefficients, so it applies to
the least live source even when several different rows own the parent.
-/
namespace CollatzConjecture.OriginalSharedTowerRankStep

open Function
open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (S paperRequests)
open LeastLiveSourceRank
open OriginalSharedTowerRankTable (Bound bounds check_ray phase_data)
open OriginalFourthSharedTowerReduction (upperStart lowerStart)
open OriginalSinglePairReduction (upper Q)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 1500000

noncomputable abbrev least (P : ℕ) := tau Nat.size paperRequests P
noncomputable abbrev price := TauRankReduction.Vtau Nat.size paperRequests

private theorem same_class {P a u : ℕ} {b : Bound} (tier : b∈bounds) (depth : b.height ≤ a)
    (dyadic : 2^b.bits∣729*P+166) (mass : 8192*P+25=3^a*u) : P ≡ b.residue [MOD b.modulus] := by
  obtain ⟨_,minHeight,db,dt⟩:=phase_data tier
  have binary := Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 729).pow_left b.bits)
    (Nat.ModEq.add_right_cancel' 166 ((Nat.modEq_zero_iff_dvd.mpr dyadic).trans (Nat.modEq_zero_iff_dvd.mpr db).symm))
  have deep : 6561∣8192*P+25 := mass ▸ ((pow_dvd_pow 3 (by omega : 8 ≤ a)).trans (dvd_mul_right ..))
  have tern := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 6561 8192)
    (Nat.ModEq.add_right_cancel' 25 ((Nat.modEq_zero_iff_dvd.mpr deep).trans (Nat.modEq_zero_iff_dvd.mpr dt).symm))
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 6561).pow_left b.bits)).mp ⟨binary,tern⟩

private theorem compatible {r : RequestRay} {b : Bound} {v : ℕ} (phase : parent r v ≡ b.residue [MOD b.modulus]) :
    r.parentBase%(r.parentStride.gcd b.modulus)=b.residue%(r.parentStride.gcd b.modulus) := by
  let g:=r.parentStride.gcd b.modulus
  have reduced:=phase.of_dvd (Nat.gcd_dvd_right r.parentStride b.modulus)
  obtain ⟨h,eqn⟩:=Nat.gcd_dvd_left r.parentStride b.modulus
  change r.parentStride=g*h at eqn
  change (r.parentBase+r.parentStride*v)%g=b.residue%g at reduced
  rwa [eqn,Nat.mul_assoc,Nat.add_mul_mod_self_left] at reduced

private theorem raise_height {h a M N : ℕ} (pos : 1 ≤ h) (depth : h ≤ a)
    (base : 2^(h-1)*M ≤ 3^h*N) : 2^(a-1)*M ≤ 3^a*N := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le depth
  have scaled:=Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)
  rw [show h+k-1=h-1+k by omega,pow_add,pow_add]
  simpa only [Nat.mul_right_comm] using scaled

/-- Affine domination at a compatible request makes the larger partner
strictly smaller than the actual source, independently of its survival. -/
theorem below_source {P a u v : ℕ} {b : Bound} (tier : b∈bounds) (depth : b.height ≤ a)
    (dyadic : 2^b.bits∣729*P+166) (mass : 8192*P+25=3^a*u)
    {r : RequestRay} (mem : r∈paperRequests) (eqn : parent r v=P) : upperStart a u<source r v := by
  have coord:=compatible (eqn.symm ▸ same_class tier depth dyadic mass)
  obtain ⟨constant,slope⟩:=(check_ray mem tier).resolve_left (not_not.mpr coord)
  have at_parent : 2^(b.height-1)*(8192*P+25) ≤ 3^b.height*source r v := by
    rw [←eqn];unfold parent source
    calc
      _ = 2^(b.height-1)*(8192*r.parentBase+25)+(2^(b.height-1)*(8192*r.parentStride))*v := by ring
      _ ≤ 3^b.height*r.sourceBase+(3^b.height*r.sourceStride)*v :=
        Nat.add_le_add constant (Nat.mul_le_mul_right v slope)
      _ = _ := by ring
  have minHeight:=(phase_data tier).2.1
  have budget:=raise_height (by omega : 1 ≤ b.height) depth at_parent
  have ah : a-1+1=a := by omega
  have power : 8192*P+25=3^((a-1)+1)*u := by rwa [ah]
  apply (OriginalFourthUpperTowerBridge.small_iff power).mpr
  rwa [ah]

theorem below_rank {P a u : ℕ} {b : Bound} (tier : b∈bounds) (depth : b.height ≤ a)
    (dyadic : 2^b.bits∣729*P+166) (mass : 8192*P+25=3^a*u)
    (sparse : S P) : upperStart a u<least P := by
  obtain ⟨r,mem,v,_,par,_,live⟩:=sparse_iff.mp sparse
  have exists_live : ∃ x,LiveFor Nat.size paperRequests P x := ⟨_,r,mem,v,rfl,par,live⟩
  obtain ⟨s,m,w,src,atP,_⟩:=tau_spec exists_live
  exact (below_source tier depth dyadic mass m atP).trans_eq src

/-- One callback for all seven binary precisions in the certificate.
The two trajectories have independently timed physical contacts. -/
theorem step {P a u K : ℕ} {b : Bound} (tier : b∈bounds) (depth : b.height ≤ a)
    (dyadic : 2^b.bits∣729*P+166) (mass : 8192*P+25=3^a*u) (sparse : S P)
    (raw : SourceRule paperRequests) (rows : RayBounds paperRequests K)
    {I : ℕ→Prop} (inv : ∀ x,I x ↔ I (T x)) (below : TriplingAgreementBelowWith price I P) :
    OriginalSinglePairReduction.Q I P := by
  obtain ⟨bits,minHeight,_⟩:=phase_data tier
  have low : 128∣729*P+166 := (pow_dvd_pow 2 bits).trans dyadic
  have phase : P%128=106 := by obtain ⟨q,h⟩:=low;omega
  have paired:=OriginalFourthSharedTowerReduction.paired phase (by omega : 8 ≤ a) mass
  have cheap:=below_rank tier depth dyadic mass sparse
  have strict : lowerStart a u<upperStart a u := by have :=paired.relation;omega
  exact TauRankReduction.step_tau_two_meetings (i:=7) (j:=a-8+20) (i':=4) (j':=a-1+17)
    raw rows inv sparse below paired.lower_pos (strict.trans cheap) paired.upper_pos cheap
    paired.lower.symm paired.upper_hit.symm

#print axioms below_source
#print axioms below_rank
#print axioms step
end CollatzConjecture.OriginalSharedTowerRankStep
