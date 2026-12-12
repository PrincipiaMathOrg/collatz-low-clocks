import Collatz.Community.Ledger.OriginalSharedTowerRequestCrossing

/-! # A second smaller original request from the height-fifty donor

Two published rays have exactly the same source. Their lower arms meet
after different lengths of the ordinary odd run. The smaller gate's upper
arm reaches a translate of the positive center one at clock 103.
-/

namespace CollatzConjecture.OriginalSharedTowerSecondRequest

open Function
open OriginalFourthSharedTowerReduction (upperStart)
open OriginalSharedTowerInputs (Physical)
open OriginalSharedTowerRequestCrossing (child Crossing)
open OriginalSinglePairReduction (upper)
open OriginalFiniteGateReduction (Earlier)
open TriplingOneFamilySparseRequests (RequestRay source parent drops)
open TriplingMersenneSupport (S paperRequests)
open OneFamilyChainEndToEnd (V)
open private from_chunk from Collatz.Community.Ledger.OriginalPairSparseInheritance
open private lift_at from Collatz.Community.Ledger.OriginalFourthUpperPartner
open private raw_line from Collatz.Community.Ledger.OriginalSharedTowerInputs
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

def ray : RequestRay := ⟨514047,497664,526384522,509607936⟩

set_option maxHeartbeats 3500000 in
theorem ray_mem : ray∈paperRequests :=
  from_chunk 194 35 (by decide +kernel) (by decide +kernel)

def second (t : ℕ) := parent ray t

theorem source_same (t : ℕ) : source ray t=source OriginalSharedTowerRequestCrossing.ray t := rfl

theorem line (t : ℕ) : second t=1024*source OriginalSharedTowerRequestCrossing.ray t+394 := by
  change 526384522+509607936*t=1024*(514047+497664*t)+394
  ring

theorem child_relation (t : ℕ) : 3*child t+298=4*second t := by
  change 3*(701845930+679477248*t)+298=4*(526384522+509607936*t)
  ring

structure Ownership (B t : ℕ) : Prop where
  sparse : S (second t)
  smaller : second t<child t
  earlier : Earlier V (child t) (second t)
  scale : 152*second t<B ∧ B<153*second t

private theorem unit_pos {B u : ℕ} (mass : 8192*B+25=3^50*u) : 0<u := by
  cases u with
  | zero => simp only [Nat.mul_zero] at mass;omega
  | succ n => exact Nat.succ_pos _

private theorem price {B D Y u : ℕ} (mass : 8192*B+25=3^50*u)
    (donor : Y+1=2^49*u) (eqn : D=1024*Y+394) (pos : 1≤u) : 152*D<B ∧ B<153*D := by
  norm_num1 at mass donor
  constructor <;> linarith only [mass,donor,eqn,pos]

/-- The same surviving donor proves ownership for any specified shared ray cofactor. -/
theorem ownership {B u t : ℕ} (sC : S (child t)) (mass : 8192*B+25=3^50*u)
    (sourceEq : source OriginalSharedTowerRequestCrossing.ray t=upperStart 50 u)
    (live : drops (upperStart 50 u) (upperStart 50 u).size (upperStart 50 u)=false) :
    Ownership B t := by
  have sp : S (second t) := by
    have profile : second t%144=10 := by
      change (526384522+509607936*t)%144=10
      rw [Nat.add_mod,Nat.mul_mod,show 509607936%144=0 by decide,zero_mul];rfl
    rw [←sourceEq,←source_same] at live
    exact TriplingOneFamilySparseRequests.sparse_of_request ray_mem
      (by decide : 0<ray.parentStride) profile live
  have small : second t<child t := by
    change 526384522+509607936*t<701845930+679477248*t
    linarith only [Nat.zero_le t]
  have phase := TriplingOneFamilySparseRequests.sparse_profile sp
  have earlier : Earlier V (child t) (second t) := by
    have low : V (second t)=second t := TriplingOneFamilySparseRequests.rank_at_sparse sp
    have high : V (child t)=child t := TriplingOneFamilySparseRequests.rank_at_sparse sC
    exact ⟨Nat.add_pos_left (by decide : 0<526384522) _,
      (show second t ≡ 10 [MOD 144] from phase).of_dvd (by decide : 9∣144),
      low.trans_lt (small.trans_eq high.symm)⟩
  have pos:=unit_pos mass
  have yline : upperStart 50 u+1=2^49*u := Nat.sub_add_cancel (Nat.mul_pos (by decide) pos)
  exact ⟨sp,small,earlier,price mass yline ((line t).trans (congrArg (fun y:ℕ=>1024*y+394) sourceEq)) pos⟩

theorem second_at {B u : ℕ} (ph : Physical B) (mass : 8192*B+25=3^50*u) (trits : u%243=218) :
    ∃ t, source OriginalSharedTowerRequestCrossing.ray t=upperStart 50 u ∧
      Crossing B (child t) ∧ Ownership B t := by
  obtain ⟨t,src,cross⟩:=OriginalSharedTowerRequestCrossing.crossing ph mass trits
  exact ⟨t,src,cross,ownership cross.sparse mass src
    (OriginalSharedTowerDonorSurvival.physical ph (by decide) mass)⟩

private abbrev u0 : ℕ := 649099474797009
private abbrev z0 : ℕ := 150859180141046389940285332
private abbrev d0 : ℕ := 374180371561240882192644562746762

/-- The two actual states from D on the same dyadic address as the first child. -/
theorem centers {B D u z : ℕ} (mass : 8192*B+25=3^50*u)
    (Dline : D=1024*upperStart 50 u+394) (address : 729*B+166=2^38*z) :
    T^[82] D+1=9*2^28*z ∧ T^[103] (upper D)=1+9*2^7*z := by
  have pos:=unit_pos mass
  have yline : upperStart 50 u+1=2^49*u := Nat.sub_add_cancel (Nat.mul_pos (by decide) pos)
  have relation : 3^56*u+1341647=2^51*z := by
    norm_num1 at mass address ⊢
    linarith only [mass,address]
  have near : u ≡ u0 [MOD 2^51] := by
    apply Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime (2^51) (3^56))
    apply Nat.ModEq.add_right_cancel' 1341647
    rw [relation]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).trans
      (by decide +kernel : 0 ≡ 3^56*u0+1341647 [MOD 2^51])
  let t:=u/(2^51)
  have res : u%(2^51)=u0 := near
  have uline : u=u0+2^51*t := (Nat.mod_add_div u (2^51)).symm.trans (congrArg (fun r=>r+2^51*t) res)
  have zr : z=z0+3^56*t := by
    dsimp only [u0,z0] at uline ⊢
    norm_num1 at uline relation ⊢
    linarith only [uline,relation]
  have dr : D=d0+2^110*t := by
    dsimp only [u0,d0] at uline ⊢
    norm_num1 at uline yline ⊢
    linarith only [uline,yline,Dline]
  have ur : upper D=3367623344051167939733801064720857+(9*2^110)*t := by
    change 9*D-1=_
    rw [dr,show 9*(d0+2^110*t)=(3367623344051167939733801064720857+(9*2^110)*t)+1 by
      dsimp only [d0];ring,Nat.add_sub_cancel]
  constructor
  · have run:=lift_at (n:=82) (a:=d0) (step:=2^110) (u:=2^28)
      (base:=364463575316531388006968752789782527) (slope:=9*2^28*3^56)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) t
    rw [dr,zr,run];dsimp only [z0];ring
  · have run:=lift_at (n:=103) (a:=3367623344051167939733801064720857)
      (step:=9*2^110) (u:=9*2^7) (base:=1+9*2^7*z0) (slope:=9*2^7*3^56)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) t
    rw [ur,zr,run];ring

private theorem end_two {a : ℕ} (mod_four : a%4=3) : T^[2] (3*a-1)=T^[2] (a-1) := by
  let t:=a/4
  have form : a=3+4*t := (Nat.mod_add_div a 4).symm.trans (congrArg (fun r=>r+4*t) mod_four)
  have hi : 3*a-1=8+2^2*(3*t) := by rw [form];omega
  have lo : a-1=2+2^2*t := by rw [form];omega
  rw [hi,lo,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show T^[2] 8=2 by decide,show shortcutSlope 2 8=1 by decide,
    show T^[2] 2=2 by decide,show shortcutSlope 2 2=3 by decide,one_mul]

private theorem crest {x h u : ℕ} (pos : 0<u) (addr : x+1=2^h*u) : T^[h] x=3^h*u-1 := by
  have form : x=2^h*u-1 := by omega
  rw [form,signedFive_adaptive_odd_run h u pos]

/-- The two lower arms agree after their unequal odd runs and two ordinary steps. -/
theorem negative_of_heads {C D k w : ℕ}
    (cHead : T^[81] C+1=2^31*(4^k*w)) (dHead : T^[82] D+1=9*2^28*(4^k*w))
    (phase : w%4=3) : T^[2*k+114] C=T^[2*k+112] D := by
  have wp : 0<w := Nat.pos_of_ne_zero (by rintro rfl;exact (by decide : ¬((0:ℕ)%4=3)) phase)
  let a:=3^(2*k+30)*w
  have four : 4^k=(2:ℕ)^(2*k) := (pow_mul 2 2 k).symm
  have c := crest wp (cHead.trans (show 2^31*(4^k*w)=2^(2*k+31)*w by rw [four,pow_add];ring))
  have d := crest (Nat.mul_pos (by decide : 0<9) wp)
    (dHead.trans (show 9*2^28*(4^k*w)=2^(2*k+28)*(9*w) by rw [four,pow_add];ring))
  have atC : 3^(2*k+31)*w=3*a := by
    dsimp only [a];rw [show 2*k+31=(2*k+30)+1 by omega,pow_succ];ring
  have atD : 3^(2*k+28)*(9*w)=a := by
    dsimp only [a];rw [show 2*k+30=(2*k+28)+2 by omega,pow_add];ring
  rw [atC] at c
  rw [atD] at d
  have unit : 3^(2*k+30) ≡ 1 [MOD 4] := by
    rw [show 2*k+30=2*(k+15) by omega,pow_mul]
    simpa only [one_pow] using (show (3:ℕ)^2 ≡ 1 [MOD 4] by decide).pow (k+15)
  have modA : a%4=3 := by
    have value : a ≡ 3 [MOD 4] := by
      dsimp only [a]
      simpa only [Nat.one_mul] using unit.mul (show w ≡ 3 [MOD 4] from phase)
    exact value
  calc
    T^[2*k+114] C = T^[2] (T^[2*k+31] (T^[81] C)) := by
      rw [←iterate_add_apply,←iterate_add_apply,show 2+(2*k+31)+81=2*k+114 by omega]
    _ = T^[2] (T^[2*k+28] (T^[82] D)) := by rw [c,d];exact end_two modA
    _ = T^[2*k+112] D := by
      rw [←iterate_add_apply,←iterate_add_apply,show 2+(2*k+28)+82=2*k+112 by omega]

/-- The first gate's already certified upper contact supplies its lower head at 81. -/
theorem negative {B C D u k w : ℕ} (binary : B%128=106) (mass : 8192*B+25=3^50*u)
    (Dline : D=1024*upperStart 50 u+394) (address : 729*B+166=2^38*(4^k*w))
    (phase : w%4=3) (first : T^[78] C=T^[4] (upper B)) :
    T^[2*k+114] C=T^[2*k+112] D := by
  have fromFirst : T^[81] C=T^[7] (upper B) :=
    (iterate_add_apply T 3 78 C).trans ((congrArg (T^[3]) first).trans (iterate_add_apply T 3 4 (upper B)).symm)
  have eqn:=raw_line binary
  rw [show 9=7+2 by decide,iterate_add_apply T 7 2,OriginalRowZeroInheritedCallback.source_upper] at eqn
  have cHead : T^[81] C+1=2^31*(4^k*w) := by
    rw [fromFirst]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<128)
    exact eqn.trans (address.trans (by ring))
  exact negative_of_heads cHead (centers mass Dline address).1 phase

#print axioms second_at
#print axioms centers
#print axioms negative
end CollatzConjecture.OriginalSharedTowerSecondRequest
