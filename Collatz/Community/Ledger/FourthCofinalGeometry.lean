import Collatz.Community.Ledger.FourthCofinalTail
namespace CollatzConjecture.FourthCofinalGeometry
open Function FourthCofinalPrefix
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000

def height (t : ℕ) := 666+54*t
def gate (t : ℕ) := D (2^height t)
def q (t : ℕ) := gate t/3456
def parent (t : ℕ) := 14960961401998378752*gate t+91

private theorem period (A M B E : ℕ) (base : A%M=E) (step : E*B%M=E) (t : ℕ) :
    A*B^t%M=E := by
  induction t with
  | zero=>simpa using base
  | succ t ih=>
    rw [pow_succ,←Nat.mul_assoc,Nat.mul_mod,ih,Nat.mul_mod_mod]
    exact step

set_option exponentiation.threshold 1000 in
private theorem scale_form (t : ℕ) :
    1584*2^120*2^height t=(1584*2^786)*(2^54)^t := by
  unfold height
  rw [pow_add,pow_mul]
  generalize (2^54)^t=u
  ring

theorem address (t : ℕ) : gate t=298+3456*q t ∧ q t%9=4 ∧ q t%131072=87380 := by
  let w:=1584*2^120*2^height t
  let M:=4076863488
  have h : w%M=754974720 := (congrArg (fun a : ℕ=>a%M) (scale_form t)).trans
    (period _ M _ _ (by decide +kernel) (by decide +kernel) t)
  let z:=w/M
  have hz : w=754974720+4076863488*z := (Nat.mod_add_div w M).symm.trans
    (congrArg (fun v : ℕ=>v+4076863488*z) h)
  have subtract (n : ℕ) : 754974720+n-4310=754970410+n := by
    clear * - n
    omega
  have shape : gate t=754970410+4076863488*z :=
    (congrArg (fun u : ℕ=>u-4310) hz).trans (subtract _ )
  have divPhase (u : ℕ) : (754970410+4076863488*u)/3456=218452+1179648*u := by
    clear * - u
    rw [show 754970410+4076863488*u=754970410+3456*(1179648*u) by ring,Nat.add_mul_div_left _ _ (by decide : 0<3456)]
  have idx : q t=218452+1179648*z := (congrArg (fun u : ℕ=>u/3456) shape).trans (divPhase z)
  have finalPhase (u : ℕ) : 754970410+4076863488*u=298+3456*(218452+1179648*u) ∧
      (218452+1179648*u)%9=4 ∧ (218452+1179648*u)%131072=87380 := by
    clear * - u
    refine ⟨by ring,?_,?_⟩
    · rw [show 1179648*u=9*(131072*u) by ring,Nat.add_mul_mod_self_left]
    rw [show 1179648*u=131072*(9*u) by ring,Nat.add_mul_mod_self_left]
  exact ⟨shape.trans ((finalPhase z).1.trans (congrArg (fun u=>298+3456*u) idx.symm)),
    (congrArg (fun u=>u%9) idx).trans (finalPhase z).2.1,
    (congrArg (fun u=>u%131072) idx).trans (finalPhase z).2.2⟩

theorem inside (t j : ℕ) (lim : j ≤ max 768 (gate t).log2) :
    2<shortcutStep^[j] (gate t) ∧ gate t+288<196609*shortcutStep^[j] (gate t) ∧
      shortcutStep^[j] (gate t)≠shortcutStep^[j] (9*gate t-1) := by
  let h:=height t
  let v:=2^h
  have pv : 0<v := Nat.two_pow_pos _
  by_cases early : j≤120
  · exact first v j pv early
  let d:=gate t
  have form : d=1584*2^120*v-4310 := rfl
  have pos : 0<d := by rw [form];omega
  have bound : d.log2<h+131 := by
    apply (Nat.log2_lt (by omega : d≠0)).mpr
    rw [pow_add,form];change 1584*2^120*v-4310<v*2^131;omega
  have len : 768≤h+131 := by unfold h height;omega
  change j ≤ max 768 d.log2 at lim
  let k:=j-120
  have eq : j=k+120 := by unfold k;omega
  have fit : k≤h+11 := by unfold k;omega
  obtain ⟨lo,up⟩:=exits v pv
  let u:=3^101*1584
  let y:=3^69*(14256*v)-17
  have big : 2^11*(d+288)<2^h*u-1 := by rw [form];change _<v*u-1;unfold u;omega
  have gap : 3^11*(y+1)≤2^h*u-1 := by change _≤v*u-1;unfold y u;omega
  have p:=FourthCofinalTail.padded d h u y k (by decide) fit big gap
  change shortcutStep^[120] d=3^101*(1584*v)-1 at lo
  change shortcutStep^[120] (9*d-1)=y at up
  have rearrange (a b c : ℕ) : a*(b*c)-1=c*(a*b)-1 :=
    congrArg (fun n : ℕ=>n-1) ((Nat.mul_assoc a b c).symm.trans (Nat.mul_comm (a*b) c))
  have el : shortcutStep^[120] d=2^h*u-1 := lo.trans (rearrange _ _ _)
  change 2<shortcutStep^[j] d ∧ d+288<196609*shortcutStep^[j] d ∧ shortcutStep^[j] d≠shortcutStep^[j] (9*d-1)
  rw [eq];simp only [iterate_add_apply,el,up]
  have finish (b x y : ℕ) (a : b+288<x ∧ y<x) : 2<x ∧ b+288<196609*x ∧ x≠y := by
    clear * - a
    omega
  exact finish _ _ _ p
#print axioms address
#print axioms inside
end CollatzConjecture.FourthCofinalGeometry
