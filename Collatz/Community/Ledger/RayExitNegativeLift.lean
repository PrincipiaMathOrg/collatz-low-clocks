import Collatz.Community.Ledger.RayFortyExitG

/-! Exact k=1, H=3, e=2, h=2 lift, including the odd multiplier in t+1. -/
namespace CollatzConjecture.RayExitNegativeLift
set_option maxHeartbeats 260000
abbrev x (v : ℕ) := 8938342108+31381059609*v

def Phase (N v : ℕ) : Prop :=
  ∃ t z w : ℕ, 1225≤z ∧ z%2=1 ∧ t+1=2^N*z ∧
    27*x v+1=2048*t ∧ x v=1+4*w ∧ w%2=1 ∧
    let p:=(3*w+1)/2
    let q:=3*(p-1)/4
    let C:=3*((q+2)/4)
    (p-1)%16=8 ∧ (q+2)%8=4 ∧ C=16*t+1 ∧ ((C-1)/4)%8=4

private theorem mkPhase (v t z : ℕ) {N : ℕ} (big : 1225≤z) (odd : z%2=1)
    (ht : t+1=2^N*z) (ot : t%2=1) (e : 27*x v+1=2048*t) : Phase N v := by
  let j:=152*t-2*x v-1
  have hj : x v=237+256*j := by unfold j; omega
  refine ⟨t,z,59+64*j,big,odd,ht,e,by omega,by omega,?_⟩
  change ((3*(59+64*j)+1)/2-1)%16=8 ∧ _
  have ep : (3*(59+64*j)+1)/2=89+96*j := by omega
  have eq : 3*(89+96*j-1)/4=66+72*j := by omega
  have ec : 3*((66+72*j+2)/4)=51+54*j := by omega
  rw [ep,eq,ec]
  have hC : 51+54*j=16*t+1 := by omega
  rw [hC]
  omega

theorem lift (N A : ℕ) (h : 8≤N) :
    ∃ a, A≤a ∧ ∀ z, Phase N (a+2^(N+12)*z) := by
  let S:ℕ:=27*31381059609
  let B:ℕ:=27*8938342108+2049
  have cop : Nat.Coprime S (2^(N+12)) :=
    (show Nat.Coprime S 2 by decide).pow_right _
  obtain ⟨a,ha,hit⟩:=RayFortyExitG.affine_refinement cop (by positivity) B
    (2^(N+11)) (A+1225*2^(N+11))
  refine ⟨a,by omega,?_⟩
  intro i
  let v:=a+2^(N+12)*i
  let D:=2^(N+11)
  let Y:=B+S*v
  have dp : 0<D := by unfold D;positivity
  have mod : Y%(2*D)=D := by
    have e:=hit i
    change Y%2^(N+12)=D%2^(N+12) at e
    rw [show 2^(N+12)=2*D by unfold D;rw [pow_succ 2 (N+11)];ring] at e
    exact e.trans (Nat.mod_eq_of_lt (by omega))
  let z:=1+2*(Y/(2*D))
  have eq : Y=D*z := by
    have b:=Nat.mod_add_div Y (2*D)
    rw [mod] at b
    unfold z
    exact b.symm.trans (by ring)
  have big : 1225≤z := by
    have ev : a≤v:=Nat.le_add_right _ _
    have vy : v≤Y := by unfold Y S B;omega
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [←eq,Nat.mul_comm D]
    unfold D
    omega
  have exactY : 27*x v+2049=2048*(2^N*z) := by
    calc
      _ = Y := by unfold Y S B x;ring
      _ = D*z := eq
      _ = _ := by unfold D;rw [pow_add];ring
  have even : (2^N*z)%2=0 := by
    obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
    rw [hj,pow_succ]
    rw [show 2^j*2*z=2*(2^j*z) by ring]
    omega
  have e : 27*x v+1=2048*(2^N*z-1) := by omega
  have ot : (2^N*z-1)%2=1 := by omega
  exact mkPhase v (2^N*z-1) z big (by unfold z;omega) (by omega) ot e

#print axioms lift
end CollatzConjecture.RayExitNegativeLift
