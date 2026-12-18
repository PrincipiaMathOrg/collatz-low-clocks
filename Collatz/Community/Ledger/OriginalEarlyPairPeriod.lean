import Collatz.Community.Ledger.OriginalEarlyPairClockTransfer
import Collatz.Community.Ledger.OriginalMeetingCylinder

/-! # Exact periodicity of reductions made before the parent tips meet

The upper bound on all four clocks is fixed. The child can be any
positive original pair in the row-zero residue class at the selected
price. A common period transports every certificate in either direction.
-/
namespace CollatzConjecture.OriginalEarlyPairPeriod

open Function OriginalEarlyPairRigidity OriginalEarlyPairClockTransfer
open private line digits size compare_fee from Collatz.Community.Ledger.OriginalEarlyPairRigidity
open private factor from Collatz.Community.Ledger.OriginalEarlyPairClockTransfer
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 400000

def bank (m : ℕ) := 2^m*3^(m+2)
def period (m : ℕ) := 2^m*(144*bank m)
def threshold (m F : ℕ) := 20*(3^m*3^m)+2*F*3^m+1

def Early (m F B : ℕ) : Prop :=
  ∃ C>0, C%144=10 ∧ F*C ≤ B ∧ ∃ i ≤ m, ∃ j ≤ m, ∃ k ≤ m, ∃ l ≤ m, ∃ s,
    Contacts B C i j k l s ∧ ¬Sync B (max i k)

private theorem divides {m j : ℕ} (early : j ≤ m) (C : ℕ) (s : Bool) :
    coeff m j s C ∣ bank m := by
  rw [factor];unfold bank
  have e : exponent s ≤ 2 := by cases s <;> decide
  exact Nat.mul_dvd_mul (pow_dvd_pow 2 (Nat.sub_le ..))
    (pow_dvd_pow 3 (show odds C j s ≤ m+2 from Nat.add_le_add ((shortcutOddCount_le ..).trans early) e))

private theorem invariant {m i n : ℕ} (early : i ≤ m) (np : 0 < n) (s : Bool) (t : ℕ) :
    coeff m i s (n+2^m*t)=coeff m i s n := by
  have a : arm s (n+2^m*t)=arm s n+2^i*(2^(m-i)*(mult s*t)) := by
    have eqn : 2^m=2^i*2^(m-i) := by rw [←pow_add,Nat.add_sub_of_le early]
    cases s with
    | false => simp only [arm,mult,Bool.false_eq_true,ite_false,Nat.one_mul,eqn];ring
    | true =>
      change 9*(n+2^m*t)-1=(9*n-1)+2^i*(2^(m-i)*(9*t))
      rw [Nat.mul_add,show 9*(2^m*t)=2^i*(2^(m-i)*(9*t)) by rw [eqn];ring];omega
  unfold coeff;rw [a,shortcutSlope_add_pow]

private theorem sync {m i B : ℕ} (early : i ≤ m) (big : 20*(3^m*3^m) ≤ B) (t : ℕ) :
    Sync (B+2^m*t) i ↔ Sync B i := by
  have pos : 0 < (3:ℕ)^m := by positivity
  have floor : 3^m ≤ 3^m*3^m := Nat.le_mul_of_pos_right _ pos
  have bits : 2^i ≤ 2*B := (Nat.pow_le_pow_right (by decide : 0 < 2) early).trans
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) m).trans (by clear * - big floor;omega))
  rw [show 2^m=2^i*2^(m-i) by rw [←pow_add,Nat.add_sub_of_le early],Nat.mul_assoc]
  exact OriginalMeetingCylinder.translate (by clear * - pos floor big;omega) bits _

private theorem profile (C a t : ℕ) : (C+2^a*(144*t))%144=C%144 := by
  rw [show 2^a*(144*t)=144*(2^a*t) by ring]
  exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl

theorem advance {m F B : ℕ} (large : threshold m F ≤ B) (old : Early m F B) :
    Early m F (B+period m) := by
  obtain ⟨C,cp,pc,fee,i,ie,j,je,k,ke,l,le,s,h,apart⟩:=old
  have big : 20*(3^m*3^m) ≤ B := by unfold threshold at large;omega
  have gap : 2*F*3^m < B := by unfold threshold at large;omega
  obtain ⟨v,vv⟩:=divides je C s
  let a:=coeff m i false B
  let c:=coeff m j s C
  have shift : period m=2^m*(c*(144*v)) := by unfold period;rw [vv];dsimp only [c];ring
  obtain ⟨_,all⟩:=translates (by omega) cp ie je ke le big gap fee h
  obtain ⟨price,hit⟩:=all (144*v)
  let Z:=C+2^m*(a*(144*v))
  have prof : Z%144=10 := by
    dsimp only [Z];rw [show a*(144*v)=144*(a*v) by ring,profile,pc]
  rw [shift]
  exact ⟨Z,Nat.add_pos_left cp _,prof,price,i,ie,j,je,k,ke,l,le,s,hit,fun bad=>
    apart ((sync (max_le ie ke) big _).mp bad)⟩

private theorem remove_price {a c F B C x y N u v : ℕ}
    (cp : 0 < c) (small : u < N) (big : F*N ≤ B) (fee : F*(C+y) ≤ B+x)
    (steps : c*y=a*x) (eqn : a*B+u=c*C+v) (slope : F*a ≤ c) : F*C ≤ B := by
  rcases slope.eq_or_lt with equal|less
  · have balance : c*(F*y)=c*x := by
      calc _ = F*(c*y) := by ring
           _ = (F*a)*x := by rw [steps];ring
           _ = _ := by rw [equal]
    have same:=Nat.eq_of_mul_eq_mul_left cp balance
    rw [Nat.mul_add,same] at fee
    omega
  · apply Nat.le_of_mul_le_mul_left _ cp
    have cash : c*(F*C)+F*v=(F*a)*B+F*u := calc
      _ = F*(c*C+v) := by ring
      _ = F*(a*B+u) := by rw [eqn]
      _ = _ := by ring
    have left:=Nat.mul_le_mul_right B (show F*a+1 ≤ c by omega)
    rw [Nat.add_mul,one_mul] at left
    have right:=(Nat.mul_le_mul_left F small.le).trans big
    omega

theorem retreat {m F B : ℕ} (large : threshold m F ≤ B) (old : Early m F (B+period m)) :
    Early m F B := by
  obtain ⟨Z,zp,pc,fee,i,ie,j,je,k,ke,l,le,s,h,apart⟩:=old
  let P:=3^m
  let X:=B+period m
  have big : 20*(P*P) ≤ B := by dsimp only [P];unfold threshold at large;omega
  have gap : 2*F*P < B := by dsimp only [P];unfold threshold at large;omega
  have pp : 0 < P := by dsimp only [P];positivity
  have pp2 : P ≤ P*P := Nat.le_mul_of_pos_right _ pp
  have bp : 0 < B := by clear * - big pp pp2;omega
  have xp : 0 < X := Nat.add_pos_left bp _
  let a:=coeff m i false X
  let c:=coeff m j s Z
  have ap : 0 < a := (size ie false X).1
  have cp : 0 < c := (size je s Z).1
  obtain ⟨u,us,U⟩:=digits ie xp false
  obtain ⟨v,vs,V⟩:=digits je zp s
  have low : a*X+u=c*Z+v := U.symm.trans ((congrArg (fun n : ℕ=>2^m*(n+1)) h.low).trans V)
  have priceSlope : F*a ≤ c := compare_fee vs (gap.trans_le (Nat.le_add_right ..)) fee low
  have dir:=leading xp zp ie je ke le (big.trans (Nat.le_add_right ..)) h
  obtain ⟨w,ww⟩:=divides je Z s
  let t:=144*w
  let x:=2^m*(c*t)
  let y:=2^m*(a*t)
  have per : period m=x := by dsimp only [period,x,c,t];rw [ww];ring
  have start : X=B+x := by rw [←per]
  have shift : c*y=a*x := by dsimp only [x,y];ring
  have atX : a*B+a*x+u=c*Z+v := by simpa only [start,Nat.mul_add] using low
  have spare : v < a*B := (show v < 2*P from vs).trans_le
    ((show 2*P ≤ B by clear * - big pp2;omega).trans (Nat.le_mul_of_pos_left _ ap))
  have cash : c*y < c*Z := by clear * - shift atX spare;omega
  have more : y < Z := Nat.lt_of_mul_lt_mul_left cash
  let C:=Z-y
  have live : 0 < C := Nat.sub_pos_of_lt more
  have raw : Z=C+y := (Nat.sub_add_cancel more.le).symm
  have sub : a*B+u=c*C+v := by rw [raw,Nat.mul_add,shift] at atX;omega
  have paid : F*C ≤ B := remove_price cp us (by rw [show F*(2*3^m)=2*F*P by dsimp only [P];ring];omega)
    (by rw [←raw,←per];exact fee) shift sub priceSlope
  have phase : C%144=10 := by
    rw [raw] at pc
    dsimp only [y,t] at pc
    rwa [show a*(144*w)=144*(a*w) by ring,profile] at pc
  have firstA : coeff m i false B=a := (invariant ie bp false (c*t)).symm.trans (congrArg (coeff m i false) start.symm)
  have firstC : coeff m j s C=c := (invariant je live s (a*t)).symm.trans (congrArg (coeff m j s) raw.symm)
  have highA : coeff m k true B=coeff m k true X := (invariant ke bp true (c*t)).symm.trans (congrArg (coeff m k true) start.symm)
  have highC : coeff m l (!s) C=coeff m l (!s) Z := (invariant le live (!s) (a*t)).symm.trans (congrArg (coeff m l (!s)) raw.symm)
  have lower:=h.low
  have higher:=h.high
  change T^[i] (arm false X)=_ at lower
  change T^[k] (arm true X)=_ at higher
  rw [start,raw,line bp ie,line live je,firstA,firstC,show a*(c*t)=c*(a*t) by ring] at lower
  have balanced : coeff m k true X*(c*t)=coeff m l (!s) Z*(a*t) := calc
    _ = (coeff m k true X*coeff m j s Z)*t := by dsimp only [c];ring
    _ = (coeff m i false X*coeff m l (!s) Z)*t := by rw [dir]
    _ = _ := by dsimp only [a];ring
  rw [start,raw,line bp ke,line live le,highA,highC,balanced] at higher
  exact ⟨C,live,phase,paid,i,ie,j,je,k,ke,l,le,s,⟨Nat.add_right_cancel lower,Nat.add_right_cancel higher⟩,
    fun bad=>apart ((sync (max_le ie ke) big (144*bank m)).mpr bad)⟩

/-- The period and the onset are both independent of the unknown child. -/
theorem periodic {m F B : ℕ} (large : threshold m F ≤ B) :
    Early m F (B+period m) ↔ Early m F B := ⟨retreat large,advance large⟩

#print axioms periodic
end CollatzConjecture.OriginalEarlyPairPeriod
