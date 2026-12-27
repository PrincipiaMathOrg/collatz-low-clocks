import Collatz.Community.Ledger.OriginalFourthSharedTowerReduction
import Collatz.Community.Ledger.OriginalCycleCenterDescent

/-! # An ordinary meeting on the other side of the smaller sparse gate

On the dyadic address 729B+166=2^38 z, the original lower arm reaches
1+2^24 z and the child's upper arm reaches 1+z. Whole laps about 1
give two translated multiples of one cofactor. A single 45-step meeting
then relates the original pair to the smaller original pair by ordinary paths.
-/
namespace CollatzConjecture.OriginalSharedTowerCycleCrossing

open Function
open OriginalSinglePairReduction (upper Coupled)
open OriginalFourthSharedTowerReduction (upperStart)
open private lift_at from Collatz.Community.Ledger.OriginalFourthUpperPartner
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 150000

private abbrev b0 : ℕ := 56883203951246477872143880941432298
private abbrev u0 : ℕ := 649099474797009
private abbrev x0 : ℕ := 4490164458734890586311734752960249
private abbrev z0 : ℕ := 150859180141046389940285332

theorem centers {B C u z : ℕ} (mass : 8192*B+25=3^50*u)
    (child : 3*C=4096*upperStart 50 u+1278) (address : 729*B+166=2^38*z) :
    T^[14] B=1+2^24*z ∧ T^[112] (upper C)=1+z := by
  have unit : 0<u := by cases u with
    | zero => simp only [Nat.mul_zero] at mass;omega
    | succ w => exact Nat.succ_pos _
  have Yp : upperStart 50 u+1=2^49*u := Nat.sub_add_cancel (Nat.mul_pos (by decide) unit)
  have relation : 3^56*u+1341647=2^51*z := by
    norm_num1 at mass address ⊢
    linarith only [mass,address]
  have phase : u ≡ u0 [MOD 2^51] := by
    apply Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime (2^51) (3^56))
    apply Nat.ModEq.add_right_cancel' 1341647
    rw [relation]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).trans
      (by decide +kernel : 0 ≡ 3^56*u0+1341647 [MOD 2^51])
  let t:=u/(2^51)
  have residue : u%(2^51)=u0 := phase
  have unitLine : u=u0+2^51*t := (Nat.mod_add_div u (2^51)).symm.trans
    (congrArg (fun r=>r+2^51*t) residue)
  have home : B=b0+(2^38*3^50)*t := by
    dsimp only [u0,b0] at unitLine ⊢
    norm_num1 at unitLine mass ⊢
    linarith only [unitLine,mass]
  have base : z=z0+3^56*t := by
    dsimp only [u0,z0] at unitLine ⊢
    norm_num1 at unitLine relation ⊢
    linarith only [unitLine,relation]
  have opposite : upper C=x0+(3*2^112)*t := by
    have plus : 9*C=(x0+(3*2^112)*t)+1 := by
      dsimp only [u0,x0] at unitLine ⊢
      norm_num1 at unitLine Yp ⊢
      linarith only [unitLine,Yp,child]
    change 9*C-1=_
    rw [plus,Nat.add_sub_cancel]
  constructor
  · rw [home,base]
    have lift := lift_at (n:=14) (a:=b0) (step:=2^38*3^50) (u:=2^24*3^50)
      (base:=1+2^24*z0) (slope:=2^24*3^56) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
    rw [lift];ring
  · rw [opposite,base]
    have lift := lift_at (n:=112) (a:=x0) (step:=3*2^112) (u:=3) (base:=1+z0)
      (slope:=3^56) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
    rw [lift];ring

abbrev residue : ℕ := 33254801728373

/-- The small arm uses 26 odd steps and the other uses 14, with equal
total time. Their affine endpoints agree on the full residue class. -/
theorem after_laps {q : ℕ} (congruent : q%2^45=residue) :
    T^[45] (1+q)=T^[45] (1+3^12*q) := by
  let t:=q/(2^45)
  have form : q=residue+2^45*t := (Nat.mod_add_div q (2^45)).symm.trans
    (congrArg (fun r=>r+2^45*t) congruent)
  rw [form,show 1+(residue+2^45*t)=(1+residue)+2^45*t by ring,
    show 1+3^12*(residue+2^45*t)=(1+3^12*residue)+(2^45*3^12)*t by ring]
  exact (lift_at (a:=1+residue) (n:=45) (u:=1) (base:=2402465615354) (slope:=2541865828329)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) t).trans
    (lift_at (a:=1+3^12*residue) (n:=45) (u:=3^12) (by decide +kernel) (by decide +kernel) (by decide +kernel) t).symm

private theorem group_three (q j i x : ℕ) :
    T^[q+(j+i)] x=T^[q] (T^[j] (T^[i] x)) :=
  (iterate_add_apply T q (j+i) x).trans (congrArg (T^[q]) (iterate_add_apply T j i x))

private theorem clocks (k : ℕ) : 2*k+83=45+(2*(k+12)+14) ∧ 2*k+157=45+(2*k+112) := by
  constructor <;> ring

/-- Two actual ordinary meetings cross the endpoints. Each child clock is
74 later than its matching parent clock, regardless of the number of laps. -/
theorem swapped {B C u k w : ℕ} (mass : 8192*B+25=3^50*u)
    (child : 3*C=4096*upperStart 50 u+1278) (address : 729*B+166=2^38*(4^k*w))
    (congruent : (3^k*w)%2^45=residue) (first : T^[78] C=T^[4] (upper B)) :
    T^[2*k+83] B=T^[2*k+157] (upper C) ∧ Coupled B C := by
  obtain ⟨lower,other⟩:=centers mass child address
  have a : T^[2*(k+12)] (T^[14] B)=1+3^12*(3^k*w) := by
    rw [lower,show 2^24*(4^k*w)=4^(k+12)*w by rw [pow_add];ring,
      OriginalCycleCenterDescent.laps,pow_add];ring
  have b : T^[2*k] (T^[112] (upper C))=1+3^k*w := by rw [other,OriginalCycleCenterDescent.laps]
  have leftForm := (congrArg (fun n : ℕ=>T^[n] B) (clocks k).1).trans
    (group_three 45 (2*(k+12)) 14 B)
  have rightForm := (congrArg (fun n : ℕ=>T^[n] (upper C)) (clocks k).2).trans
    (group_three 45 (2*k) 112 (upper C))
  have hit : T^[2*k+83] B=T^[2*k+157] (upper C) :=
    leftForm.trans ((congrArg (T^[45]) a).trans ((after_laps congruent).symm.trans
      ((congrArg (T^[45]) b).symm.trans rightForm.symm)))
  exact ⟨hit,.inr ⟨⟨2*k+83,2*k+157,hit⟩,⟨4,78,first.symm⟩⟩⟩

#print axioms centers
#print axioms after_laps
#print axioms swapped
end CollatzConjecture.OriginalSharedTowerCycleCrossing
