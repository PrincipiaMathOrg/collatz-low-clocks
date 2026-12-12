import Collatz.Community.Ledger.OriginalTwoDonorUniformBridge
import Collatz.Community.Ledger.OriginalPostExitOriginalChild

/-! # Variable-height bridges and the cost of increasing the ternary clock

The two-callback construction extends to every lower donor height from
48 onward. After fourteen steps the signed seed −71 has reached −1.
The same 27-step ordinary word then reaches +1, and each further pair
of steps contributes one factor of three to the residual coefficient.
This gives a lower bound for any subsequent independent ordinary contact.
-/
namespace CollatzConjecture.OriginalTwoDonorVariableBridge

open Function
open OriginalSinglePairReduction (upper Invariant)
open OriginalParentReturnWords (Meet)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalPositiveCenterTwoBlock (Return)
open OriginalSignedWallIterationTariff (tariff)
open OriginalSignedWallFixedGradeDelay (Apart)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open private true_tower from Collatz.Community.Ledger.DeepMersenneMixedPurchase
open private ladder from Collatz.Community.Ledger.OriginalPostExitOriginalChild
open private of_meet component from Collatz.Community.Ledger.OriginalSinglePairReduction
open private clock from Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private prefix_replay from Collatz.Community.Ledger.OriginalSignedWallInverseClocks
local notation "T" => shortcutStep
set_option exponentiation.threshold 1024
set_option Elab.async false

/-- Here h is the donor height in excess of 48. -/
def callback (h v : ℕ) := 2^(132+3*h)*(3^12*v)-71

private theorem fourteen {z : ℕ} (pos : 0<z) : T^[14] (2^14*z-71)=3^5*z-1 := by
  obtain ⟨w,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  have seed : T^[14] (2^14-71)=3^5-1 ∧ shortcutSlope 14 (2^14-71)=3^5 := by decide +kernel
  rw [show 2^14*(w+1)-71=(2^14-71)+2^14*w by omega,shortcutIterate_add_pow,seed.1,seed.2]
  omega

theorem callback_prefix {h v : ℕ} (vp : 0<v) :
    T^[132+3*h] (callback h v)=3^(135+3*h)*v-1 := by
  let n:=118+3*h
  let z:=3^17*v
  have zp : 0<z := by dsimp only [z];positivity
  have height : 132+3*h=n+14 := by dsimp only [n];omega
  have start : callback h v=2^14*(2^n*(3^12*v))-71 := by
    unfold callback
    rw [height,pow_add];ring
  have first : 3^5*(2^n*(3^12*v))=2^n*z := by dsimp only [z];ring
  have run : T^[n] (2^n*z-1)=3^n*z-1 := by
    simpa only [List.length_replicate] using (TriplingPhysicalBitHorizonWords.itinerary (true_tower n z zp)).1
  have last : 3^n*z=3^(135+3*h)*v := by
    dsimp only [n,z]
    rw [show 135+3*h=(118+3*h)+17 by omega,pow_add (3:ℕ) (118+3*h) 17];ring
  rw [height,iterate_add_apply,start,fourteen (by positivity),first,run,last]

/-- The 27-step suffix is an identity on its entire integral progression. -/
theorem suffix {X Y : ℕ} (mass : 3^9*(X+1)=2^27*Y+1) : T^[27] X=81*Y+1 := by
  have form : X ≡ 40327370 [MOD 2^27] := by
    apply Nat.ModEq.add_right_cancel' 1
    apply Nat.ModEq.cancel_left_of_coprime (by decide +kernel : (2^27).Coprime (3^9))
    rw [mass]
    calc (2:ℕ)^27*Y+1 ≡ 1 [MOD 2^27] := by
           simpa only [Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (2^27) Y)).add_right 1
         _ ≡ 3^9*(40327370+1) [MOD 2^27] := by decide +kernel
  have rem : X%2^27=40327370 := (show X%2^27=40327370%2^27 from form).trans (by decide +kernel)
  let t:=X/2^27
  have expr : X=40327370+2^27*t := (Nat.mod_add_div X (2^27)).symm.trans (congrArg (·+2^27*t) rem)
  have seed : T^[27] 40327370=479035 ∧ shortcutSlope 27 40327370=1594323 := by decide +kernel
  rw [expr,shortcutIterate_add_pow,seed.1,seed.2]
  rw [expr] at mass
  change 19683*(40327370+134217728*t+1)=134217728*Y+1 at mass
  omega

/-- At general odd halving clock m=27+2t, the normalized endpoint is
3^(4+t)Y+1. This statement requires no admission or physical binary bits. -/
theorem position {h t v Y : ℕ} (vp : 0<v) (mass : 3^(144+3*h)*v=2^(27+2*t)*Y+1) :
    T^[(132+3*h)+(27+2*t)] (callback h v)=3^(4+t)*Y+1 := by
  let X:=3^(135+3*h)*v-1
  have large : 0<3^(135+3*h)*v := by positivity
  have sm : 3^9*(X+1)=2^27*(2^(2*t)*Y)+1 := calc
    _ = 3^9*(3^(135+3*h)*v) := by dsimp only [X];rw [Nat.sub_add_cancel large]
    _ = 3^(144+3*h)*v := by rw [show 144+3*h=9+(135+3*h) by omega,pow_add (3:ℕ) 9 _];ring
    _ = _ := mass.trans (by rw [pow_add (2:ℕ) 27 _];ring)
  have at27:=suffix sm
  have pos := ladder t (81*Y)
  have base : 81*(2^(2*t)*Y)+1=1+4^t*(81*Y) := by rw [pow_mul];ring
  have finish : 1+3^t*(81*Y)=3^(4+t)*Y+1 := by rw [pow_add];ring
  rw [show (132+3*h)+(27+2*t)=2*t+(27+(132+3*h)) by omega,iterate_add_apply,
    iterate_add_apply,callback_prefix vp]
  change T^[2*t] (T^[27] X)=_
  rw [at27,base,pos,finish]

/-- At height 48 and halving clock 27 there are 159 steps to 81Y+1. -/
theorem fixed_position {v Y : ℕ} (vp : 0<v) (mass : 3^144*v=2^27*Y+1) :
    T^[159] (OriginalTwoDonorUniformBridge.callback v)=81*Y+1 :=
  position (h:=0) (t:=0) vp mass

private theorem three {Y : ℕ} (near : Y%8=7) : T^[3] (81*Y+1)=T^[3] (upper Y) := by
  let t:=Y/8
  have e : Y=7+8*t := (Nat.mod_add_div Y 8).symm.trans (congrArg (·+8*t) near)
  have lower : 81*Y+1=568+2^3*(81*t) := by rw [e];ring
  have upperEq : upper Y=62+2^3*(9*t) := by unfold upper;omega
  rw [lower,upperEq,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show T^[3] 568=T^[3] 62 by decide,
    show shortcutSlope 3 568=1 by decide,show shortcutSlope 3 62=9 by decide]
  ring

theorem contact {h v Y : ℕ} (vp : 0<v) (mass : 3^(144+3*h)*v=2^27*Y+1) (near : Y%8=7) :
    T^[162+3*h] (callback h v)=T^[3] (upper Y) := by
  rw [show 162+3*h=3+((132+3*h)+(27+2*0)) by omega,iterate_add_apply,position (t:=0) vp mass]
  exact three near

private theorem callback_mass {h v : ℕ} (vp : 0<v) :
    callback h v+71=2^(132+3*h)*(3^12*v) := by
  have big : 71≤(2:ℕ)^(132+3*h) :=
    (by decide +kernel : 71≤2^132).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.sub_add_cancel (big.trans (Nat.le_mul_of_pos_right _ (by positivity : 0<3^12*v)))

theorem upper_contact {h v : ℕ} (vp : 0<v) :
    T^[132+3*h] (upper (callback h v))=upper (3^(96+2*h)*v-1) := by
  let z:=3^12*v
  have zp : 0<z := by dsimp only [z];positivity
  have wide : 0<2^(3*(42+h))*z := by positivity
  have center : callback h v+71=64*(2^(3*(42+h))*z) := (callback_mass vp).trans (by
    rw [show 132+3*h=6+3*(42+h) by omega,pow_add (2:ℕ) 6 _];dsimp only [z];ring)
  have start : upper (callback h v)=2^6*upper (2^(3*(42+h))*z-1) := by
    change 9*callback h v-1=64*(9*(2^(3*(42+h))*z-1)-1)
    omega
  rw [show 132+3*h=3*(42+h)+6 by omega,iterate_add_apply,start,shortcutFork_halvings,
    OriginalPositiveCenterTwoBlock.upper_route (42+h) z zp]
  have mass : 3^(2*(42+h))*z=3^(96+2*h)*v := by
    dsimp only [z];rw [show 96+2*h=2*(42+h)+12 by omega,pow_add (3:ℕ) (2*(42+h)) 12];ring
  rw [mass]

private theorem estimates (n x : ℕ) : x≤2^n*T^[n] x ∧ 2^n*(T^[n] x+1)≤3^n*(x+1) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨lo,hi⟩:=ih (T x)
    have next : x≤2*T x ∧ 2*(T x+1)≤3*(x+1) := by
      by_cases ex : Even x
      · obtain ⟨a,eqn⟩:=ex
        have ea : T (2*a)=a := TriplingProfile214ThickOriginalS.even_step a
        rw [eqn,show a+a=2*a by omega,ea]
        omega
      · have phase : x%2=1 := by have := Nat.even_iff.not.mp ex;omega
        let a:=x/2
        have eqn : x=2*a+1 := by dsimp only [a];omega
        have oa : T (2*a+1)=3*a+2 := TriplingProfile214ThickOriginalS.odd_step a
        rw [eqn,oa]
        omega
    rw [iterate_succ_apply,pow_succ' (2:ℕ),pow_succ (3:ℕ)]
    constructor
    · exact next.1.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 lo)
    · calc
        (2*2^n)*(T^[n] (T x)+1) = 2*(2^n*(T^[n] (T x)+1)) := by ring
        _ ≤ 2*(3^n*(T x+1)) := Nat.mul_le_mul_left _ hi
        _ = 3^n*(2*(T x+1)) := by ring
        _ ≤ 3^n*(3*(x+1)) := Nat.mul_le_mul_left _ next.2
        _ = _ := by ring

/-- A later ordinary meeting of the two residuals requires t+3 further
steps on at least one arm, even when its two clocks differ. -/
theorem suffix_delay {t Y i j N : ℕ} (yp : 0<Y) (li : i≤N) (ri : j≤N)
    (met : T^[i] (3^(4+t)*Y+1)=T^[j] (upper Y)) : t+3≤N := by
  let W:=3^(4+t)*Y+1
  have upperAdd : upper Y+1=9*Y := by unfold upper;omega
  have scaled : 2^N*(T^[j] (upper Y)+1)≤3^N*(9*Y) := calc
    _ = 2^(N-j)*(2^j*(T^[j] (upper Y)+1)) := by
      rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel ri]
    _ ≤ 2^(N-j)*(3^j*(upper Y+1)) := Nat.mul_le_mul_left _ (estimates j (upper Y)).2
    _ ≤ 3^(N-j)*(3^j*(upper Y+1)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) (N-j))
    _ = _ := by rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel ri,upperAdd]
  have smaller : 3^(4+t)*Y<3^(N+2)*Y := calc
    _ < W := Nat.lt_succ_self _
    _ ≤ 2^i*T^[i] W := (estimates i W).1
    _ ≤ 2^N*T^[i] W := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) li)
    _ ≤ 2^N*(T^[j] (upper Y)+1) := Nat.mul_le_mul_left _ (by exact met.le.trans (Nat.le_succ _))
    _ ≤ 3^N*(9*Y) := scaled
    _ = _ := by rw [pow_add];ring
  have expo := Nat.lt_of_mul_lt_mul_right smaller
  by_contra! bad
  exact expo.not_ge (Nat.pow_le_pow_right (by decide) (by omega))

/-- Under the original donor height margin, the ternary depth near either
positive center is bounded explicitly by the residual clock budget. -/
theorem sector_bound {h t v Y H b i j N : ℕ} (height : 2*t≤h) (yp : 0<Y)
    (mass : 3^(144+3*h)*v=2^(27+2*t)*Y+1) (phase : Y ≡ b [MOD 3^H])
    (small : b≤19) (li : i≤N) (ri : j≤N)
    (met : T^[i] (3^(4+t)*Y+1)=T^[j] (upper Y)) :
    3^H≤19*2^(2*N+21)+1 := by
  let e:=144+3*h
  let m:=27+2*t
  have mp : 0<(2:ℕ)^m := by positivity
  have big : 2^m*b+1<3^e := calc
    _ ≤ 2^m*19+1 := by gcongr
    _ ≤ 32*2^m := by omega
    _ = 2^(5+m) := by rw [pow_add];ring
    _ ≤ 3^(5+m) := Nat.pow_le_pow_left (by decide) _
    _ < 3^e := Nat.pow_lt_pow_right (by decide) (by dsimp only [e,m];omega)
  have inherited {z : ℕ} (zh : z≤H) (ze : z≤e) : 3^z∣2^m*b+1 := by
    have congr:=((phase.of_dvd (pow_dvd_pow 3 zh)).mul_left (2^m)).add_right 1
    have source : 3^z∣2^m*Y+1 := mass ▸ (pow_dvd_pow 3 ze).trans (dvd_mul_right (3^e) v)
    exact Nat.modEq_zero_iff_dvd.mp (congr.symm.trans (Nat.modEq_zero_iff_dvd.mpr source))
  have full : H≤e := by
    by_contra! bad
    exact big.not_ge (Nat.le_of_dvd (Nat.succ_pos _) (inherited bad.le le_rfl))
  have bound:=suffix_delay yp li ri met
  calc
    3^H ≤ 2^m*b+1 := Nat.le_of_dvd (Nat.succ_pos _) (inherited le_rfl full)
    _ ≤ 19*2^(2*N+21)+1 := by
      rw [Nat.mul_comm (2^m) b]
      exact Nat.add_le_add_right (Nat.mul_le_mul small (Nat.pow_le_pow_right (by decide) (by dsimp only [m];omega))) 1

#print axioms sector_bound
#print axioms callback_prefix
#print axioms position
#print axioms fixed_position
#print axioms contact
#print axioms upper_contact
#print axioms suffix_delay
end CollatzConjecture.OriginalTwoDonorVariableBridge
