import Collatz.Community.Ledger.OriginalSharedTowerSecondRequest
import Collatz.Community.Ledger.OriginalSharpTowerReference

/-! # A third earlier request on the sharp height-fifty cylinder

The positive source of row 688 enters the second child's lower orbit after
eighteen ordinary steps. Its own requested upper arm enters the same orbit.
The requested lower arm reaches a translate of one, on the same binary scale.
-/

namespace CollatzConjecture.OriginalSharpTowerThirdRequest

open Function FullHorizonOccupancy
open OriginalFourthSharedTowerReduction (upperStart)
open OriginalSharedTowerInputs (Physical)
open OriginalSharedTowerSecondRequest (centers)
open OriginalSinglePairReduction (upper)
open OriginalFiniteGateReduction (Earlier)
open OriginalRowZeroInheritedCallback (rowSource)
open TriplingOneFamilySparseRequests (RequestRay source parent drops)
open TriplingMersenneSupport (S paperRequests)
open OneFamilyChainEndToEnd (V)
open private from_chunk from Collatz.Community.Ledger.OriginalPairSparseInheritance
open private lift_at from Collatz.Community.Ledger.OriginalFourthUpperPartner
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 550000

def ray : RequestRay := ⟨623259,497664,478664074,382205952⟩

set_option maxHeartbeats 3500000 in
theorem ray_mem : ray∈paperRequests :=
  from_chunk 10 46 (by decide +kernel) (by decide +kernel)

def child (s : ℕ) := parent ray s

theorem source_pos (s : ℕ) : 0<source ray s := Nat.add_pos_left (by decide : 0<623259) _

theorem request_line (s : ℕ) : child s=768*source ray s+1162 := by
  change 478664074+382205952*s=768*(623259+497664*s)+1162
  ring

/-- Here 2^23 v is the z of 729B+166=2^38 z. -/
structure Chart (B D v s : ℕ) : Prop where
  source_hit : T^[18] (source ray s)=T^[14] D
  source_head : ∀ i≤86, source ray s≤T^[i] (source ray s)
  source_line : 59049*source ray s+114253=16*D
  source_fee : 561042*source ray s≤B
  upper_hit : T^[94] (upper (child s))=T^[82] D
  positive : T^[145] (child s)=1+243*v
  line : 19683*child s+6377122=4096*D
  scale : 730*child s<B ∧ B<731*child s
  smaller : child s<D

private abbrev u0 : ℕ := 33855921777303611129244582353
private abbrev v0 : ℕ := 938005160674460516219921138159465
private abbrev d0 : ℕ := 19516610137670298079004522058967319438650506634
private abbrev n0 : ℕ := 5288248102469555272131151297117260428092059
private abbrev e0 : ℕ := 4061374542696618448996724196186056008774702474
private abbrev up0 : ℕ := 36552370884269566040970517765674504078972322265
private abbrev s0 : ℕ := 10626141538205607140824233412738836700
private def index (t : ℕ) := s0+2^126*t

private theorem source_formula (t : ℕ) : source ray (index t)=n0+(2^137*3^5)*t := by
  change 623259+497664*(s0+2^126*t)=_
  dsimp only [s0,n0];ring

private theorem child_formula (t : ℕ) : child (index t)=e0+(2^145*3^6)*t := by
  change 478664074+382205952*(s0+2^126*t)=_
  dsimp only [s0,e0];ring

private theorem upper_formula (t : ℕ) : upper (child (index t))=up0+(2^145*3^8)*t := by
  change 9*child (index t)-1=_
  rw [child_formula,show 9*(e0+(2^145*3^6)*t)=(up0+(2^145*3^8)*t)+1 by
    dsimp only [e0,up0];ring,Nat.add_sub_cancel]

private theorem survive_head (t i : ℕ) (hi : i≤86) : source ray (index t)≤T^[i] (source ray (index t)) := by
  let r:ℕ:=40645475648565566363411099
  have near : source ray (index t) ≡ r [MOD 2^86] := by
    rw [source_formula,show (2^137*3^5)*t=2^86*((2^51*3^5)*t) by ring]
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)).trans (by decide +kernel : n0 ≡ r [MOD 2^86])
  have rates : ∀ j : Fin 87, 2^j.val ≤ shortcutSlope j.val r := by decide +kernel
  exact prefix_no_drop (near.of_dvd (pow_dvd_pow 2 hi)) (rates ⟨i,by omega⟩)

private theorem traces {D v : ℕ} (t : ℕ) (df : D=d0+(2^133*3^15)*t) (vf : v=v0+3^71*t) :
    T^[18] (source ray (index t))=T^[14] D ∧
    T^[94] (upper (child (index t)))=T^[82] D ∧ T^[145] (child (index t))=1+243*v := by
  constructor
  · rw [source_formula,df]
    exact (lift_at (n:=18) (a:=n0) (step:=2^137*3^5) (u:=2^119*3^5) (base:=32162382429022097664375127904792335500705791)
      (slope:=2^119*3^18) (by decide +kernel) (by decide +kernel) (by decide +kernel) t).trans
      (lift_at (n:=14) (a:=d0) (step:=2^133*3^15) (u:=2^119*3^15) (base:=32162382429022097664375127904792335500705791) (slope:=2^119*3^18) (by decide +kernel) (by decide +kernel) (by decide +kernel) t).symm
  constructor
  · rw [upper_formula,df]
    exact (lift_at (n:=94) (a:=up0) (step:=2^145*3^8) (u:=2^51*3^8) (base:=19009798614382961741775791450408090741353878650879)
      (slope:=2^51*3^73) (by decide +kernel) (by decide +kernel) (by decide +kernel) t).trans
      (lift_at (n:=82) (a:=d0) (step:=2^133*3^15) (u:=2^51*3^15) (base:=19009798614382961741775791450408090741353878650879) (slope:=2^51*3^73) (by decide +kernel) (by decide +kernel) (by decide +kernel) t).symm
  · rw [child_formula,vf]
    have up:=lift_at (n:=145) (a:=e0) (step:=2^145*3^6) (u:=3^6)
      (base:=1+243*v0) (slope:=243*3^71) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
    rw [up];ring

private theorem prices {B D Y x E u : ℕ} (mass : 8192*B+25=3^50*u) (donor : Y+1=2^49*u)
    (Dline : D=1024*Y+394) (sourceLine : 59049*x+114253=16*D) (Eline : E=768*x+1162)
    (pos : 1≤u) :
    561042*x≤B ∧ 19683*E+6377122=4096*D ∧ (730*E<B ∧ B<731*E) ∧ E<D := by
  norm_num1 at mass donor
  refine ⟨?_,?_,⟨?_,?_⟩,?_⟩ <;> linarith only [mass,donor,Dline,sourceLine,Eline,pos]

theorem geometry {B D u v : ℕ} (mass : 8192*B+25=3^50*u)
    (Dline : D=1024*upperStart 50 u+394) (address : 729*B+166=2^61*v) (trits : u%3^15=9583652) :
    ∃ s, Chart B D v s := by
  have pos : 0<u := by
    cases u with
    | zero => simp only [Nat.mul_zero] at mass;omega
    | succ w => exact Nat.succ_pos _
  have yline : upperStart 50 u+1=2^49*u := Nat.sub_add_cancel (Nat.mul_pos (by decide) pos)
  have relation : 3^56*u+1341647=2^74*v := by
    norm_num1 at mass address ⊢
    linarith only [mass,address]
  have two : u ≡ u0 [MOD 2^74] := by
    apply Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime (2^74) (3^56))
    apply Nat.ModEq.add_right_cancel' 1341647
    rw [relation]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).trans
      (by decide +kernel : 0 ≡ 3^56*u0+1341647 [MOD 2^74])
  have three : u ≡ u0 [MOD 3^15] := trits
  have joined := (Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel : Nat.Coprime (2^74) (3^15))).mp ⟨two,three⟩
  let t:=u/(2^74*3^15)
  have res : u%(2^74*3^15)=u0 := Eq.trans joined (Nat.mod_eq_of_lt (by decide +kernel : u0<2^74*3^15))
  have uline : u=u0+(2^74*3^15)*t :=
    (Nat.mod_add_div u (2^74*3^15)).symm.trans (congrArg (fun r=>r+(2^74*3^15)*t) res)
  have vf : v=v0+3^71*t := by
    dsimp only [u0,v0] at uline ⊢
    norm_num1 at uline relation ⊢
    linarith only [uline,relation]
  have df : D=d0+(2^133*3^15)*t := by
    dsimp only [u0,d0] at uline ⊢
    norm_num1 at uline yline ⊢
    linarith only [uline,yline,Dline]
  have sl : 59049*source ray (index t)+114253=16*D := by
    rw [source_formula,df];dsimp only [n0,d0];ring
  obtain ⟨fee,ratio,scale,smaller⟩:=prices mass yline Dline sl (request_line _) pos
  obtain ⟨sourceHit,upperHit,positive⟩:=traces t df vf
  exact ⟨index t,sourceHit,survive_head t,sl,fee,upperHit,positive,ratio,scale,smaller⟩

theorem trits_of_pulse {B u H : ℕ} (mass : 8192*B+25=3^50*u) (pulse : OriginalSharpTowerReference.Pulse H B)
    (precision : 65≤H) : u%3^15=9583652 := by
  have ph:=pulse.of_dvd (pow_dvd_pow 3 precision)
  rw [mass,Nat.mul_left_comm (2^69) (3^50),Nat.mul_comm 1048579 (3^50)] at ph
  have ex : 3^65=3^50*3^15 := by decide +kernel
  rw [ex] at ph
  have reduced : 2^69*u ≡ 1048579 [MOD 3^15] := Nat.ModEq.mul_left_cancel' (by decide +kernel : 3^50≠0) ph
  exact Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime (3^15) (2^69))
    (reduced.trans (by decide +kernel : 1048579 ≡ 2^69*9583652 [MOD 3^15]))

private theorem advance {x y j h : ℕ} (hit : T^[j] x=T^[h] y) (s : ℕ) :
    T^[s+j] x=T^[s+h] y :=
  (iterate_add_apply T s j x).trans ((congrArg (T^[s]) hit).trans (iterate_add_apply T s h y).symm)

theorem Chart.source_exit {B D v s : ℕ} (g : Chart B D v s) : T^[86] (source ray s)=T^[82] D :=
  advance g.source_hit 68

structure Owned (B D v s : ℕ) : Prop extends Chart B D v s where
  sparse : S (child s)
  earlier : Earlier V D (child s)
  source_live : drops (source ray s) (source ray s).size (source ray s)=false

/-- After the certified head the source shadows the second child's long odd
run. The existing two-step fork transfers its entire horizon to the live raw parent. -/
theorem physical {B C D u k w H : ℕ} (ph : Physical B) (mass : 8192*B+25=3^50*u)
    (Dline : D=1024*upperStart 50 u+394) (sD : S D) (addr : 729*B+166=2^38*(4^k*w))
    (tall : 12≤k) (phase : w%4=3) (first : T^[78] C=T^[4] (upper B))
    (pulse : OriginalSharpTowerReference.Pulse H B) (precision : 65≤H) :
    ∃ s, Owned B D ((4^k*w)/2^23) s := by
  have four : 4^k=(2:ℕ)^(2*k) := (pow_mul 2 2 k).symm
  have dv : 2^23∣4^k*w := by rw [four];exact (pow_dvd_pow 2 (by clear * - tall; omega : 23≤2*k)).mul_right w
  have f : 4^k*w=2^23*((4^k*w)/2^23) := (Nat.mul_div_cancel' dv).symm
  have refined : 729*B+166=2^61*((4^k*w)/2^23) := addr.trans ((congrArg (fun x : ℕ => 2^38*x) f).trans (by ring))
  obtain ⟨s,g⟩:=geometry mass Dline refined (trits_of_pulse mass pulse precision)
  have dh:=(centers mass Dline addr).1
  let n:=source ray s
  have at86 : T^[86] n+1=2^(2*k+28)*(9*w) := by
    change T^[86] (source ray s)+1=_
    rw [g.source_exit,dh,four,pow_add];ring
  have tail : 2^(2*k+28)∣T^[86] n+1 := ⟨9*w,at86⟩
  have gain : 2^(2*k+28+2)≤3^(2*k+28) := by
    rw [show 2*k+28+2=2*k+30 by clear * -; omega,pow_add 2 (2*k) 30,pow_add 3 (2*k) 28]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) _) (by decide +kernel : 2^30≤3^28)
  have keep := OriginalSharedTowerDonorSurvival.funded_run tail gain
  have head : ∀ i≤2*k+116, n≤T^[i] n := by
    intro i hi
    by_cases early : i≤86
    · exact g.source_head i early
    · have dec : i=(i-86)+86 := by clear * - early; omega
      calc
        n ≤ T^[86] n := g.source_head 86 le_rfl
        _ ≤ T^[i-86] (T^[86] n) := keep _ (by clear * - hi; omega)
        _ = T^[i] n := (iterate_add_apply T (i-86) 86 n).symm.trans (congrArg (fun j:ℕ=>T^[j] n) dec.symm)
  have x : T^[2*k+116] n=T^[2*k+112] D := by
    simpa only [show 2*k+98+18=2*k+116 by clear * -; omega,show 2*k+98+14=2*k+112 by clear * -; omega]
      using advance g.source_hit (2*k+98)
  have branch := OriginalSharedTowerSecondRequest.negative ph.binary mass Dline addr phase first
  have a : T^[2*k+114] C=T^[2*k+40] (upper B) := by
    simpa only [show 2*k+36+78=2*k+114 by clear * -; omega,show 2*k+36+4=2*k+40 by clear * -; omega]
      using advance first (2*k+36)
  have hh : T^[2*k+116] n=T^[2*k+42] (rowSource B) := by
    calc _ = _ := x.trans (branch.symm.trans a)
         _ = _ := by
           rw [show 2*k+42=(2*k+40)+2 by clear * -; omega,iterate_add_apply T (2*k+40) 2,
             OriginalRowZeroInheritedCallback.source_upper]
  have np : 0<n := source_pos s
  have fee:=g.source_fee
  have small : n<rowSource B := by
    change 561042*n≤B at fee
    unfold rowSource
    clear * - np fee
    omega
  have bits:=Nat.size_le_size small.le
  have live:=OriginalRowZeroInheritedCallback.inherited (j:=2*k+116) (t:=2*k+42) small ph.live hh head (by clear * - bits; omega)
  have profile : child s%144=10 := by
    change (478664074+382205952*s)%144=10
    rw [Nat.add_mod,Nat.mul_mod,show 382205952%144=0 by decide,zero_mul];rfl
  have sp : S (child s) := TriplingOneFamilySparseRequests.sparse_of_request ray_mem
    (by decide : 0<ray.parentStride) profile live
  have ce : V (child s)=child s := TriplingOneFamilySparseRequests.rank_at_sparse sp
  have de : V D=D := TriplingOneFamilySparseRequests.rank_at_sparse sD
  exact ⟨s,g,sp,⟨Nat.add_pos_left (by decide : 0<478664074) _,
    (show child s ≡ 10 [MOD 144] from profile).of_dvd (by decide : 9∣144),
    ce.trans_lt (g.smaller.trans_eq de.symm)⟩,live⟩

#print axioms geometry
#print axioms Chart.source_exit
#print axioms physical
end CollatzConjecture.OriginalSharpTowerThirdRequest
