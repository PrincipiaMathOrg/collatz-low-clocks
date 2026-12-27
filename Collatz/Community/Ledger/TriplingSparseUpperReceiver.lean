import Collatz.Community.Ledger.TriplingSparseWitness
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ClearExcept
import Collatz.Community.Ledger.TriplingSparseFirstContact
import Collatz.Community.Ledger.TriplingSparseLowerLabel
import Mathlib.Tactic.IntervalCases

namespace CollatzConjecture.TriplingSparseUpperReceiver
open Function TriplingSparseWitness

private theorem residue (x : ℕ) (unit : x%3 ≠ 0) :
    ∃ d ≤ 5, 2^d*x%9=2 := by
  have cap : x%9 < 9 := Nat.mod_lt _ (by decide)
  have pick (j : Fin 9) (hj : j.val%3≠0) : ∃ d : Fin 6, 2^d.val*j.val%9=2 := by
    revert hj j; decide +kernel
  obtain ⟨d,h⟩ := pick ⟨x%9,cap⟩ (by change (x%9)%3≠0; omega)
  refine ⟨d.val,by have := d.isLt; omega,?_⟩
  change 2^d.val*(x%9)%9=2 at h
  rwa [Nat.mul_mod, Nat.mod_mod,←Nat.mul_mod] at h

private theorem halves (d x : ℕ) : shortcutStep^[d] (2^d*x)=x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [iterate_succ_apply,pow_succ,show 2^d*2*x=2*(2^d*x) by ring]
    have eq (z : ℕ) : shortcutStep (2*z)=z := by simp [shortcutStep,Nat.even_iff]
    rw [eq,ih]

theorem inverse_prefix (h x : ℕ) (xp : 0 < x) (unit : x%3≠0) :
    ∃ g z : ℕ, g ≤ 6*h ∧ 0 < z ∧ ∀ s : ℕ,
      shortcutStep^[g] (z+2^g*s)=x+3^h*s := by
  induction h generalizing x with
  | zero => exact ⟨0,x,by decide,xp,by simp⟩
  | succ h ih =>
    obtain ⟨d,hd,res⟩ := residue x unit
    let a := 2^d*x
    let b := (2*a-1)/3
    have ra : a%9=2 := res
    have bp : 0 < b := by dsimp [b]; omega
    have br : b%3=1 := by dsimp [b]; omega
    have bo : b%2=1 := by dsimp [b]; omega
    have eqb : 3*b+1=2*a := by dsimp [b]; omega
    have block (s : ℕ) : shortcutStep^[d+1] (b+2^(d+1)*s)=x+3*s := by
      rw [iterate_succ_apply]
      have e : shortcutStep (b+2^(d+1)*s)=2^d*(x+3*s) := by
        rw [pow_succ,show 2^d*2*s=2*(2^d*s) by ring,shortcutStep,if_neg (by rw [Nat.even_iff]; omega)]
        change (3*(b+2*(2^d*s))+1)/2=_
        have val : 3*(b+2*(2^d*s))+1=2*(2^d*(x+3*s)) := by
          change 3*b+1=2*(2^d*x) at eqb
          nlinarith only [eqb]
        rw [val]; omega
      rw [e,halves]
    obtain ⟨g,z,cap,zp,ind⟩ := ih b bp (by omega)
    refine ⟨(d+1)+g,z,by omega,zp,?_⟩
    intro s
    rw [iterate_add_apply,pow_add,show 2^(d+1)*2^g*s=2^g*(2^(d+1)*s) by ring,ind,
      show 3^h*(2^(d+1)*s)=2^(d+1)*(3^h*s) by ring,block,pow_succ]
    ring

end CollatzConjecture.TriplingSparseUpperReceiver

namespace CollatzConjecture.TriplingSparseUpperReceiver
open Function TriplingSparseWitness

private theorem residue_for (a b c : ℕ) (hb : 0 < b) (cop : a.Coprime b) :
    ∃ r < b, b ∣ c+a*r := by
  letI : NeZero b := ⟨hb.ne'⟩
  let x : ZMod b := -(c:ZMod b)*(a:ZMod b)⁻¹
  refine ⟨x.val,x.val_lt, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  dsimp [x]
  rw [mul_left_comm,ZMod.coe_mul_inv_eq_one a cop,mul_one,add_neg_cancel]

theorem choose_parameter (H g z N : ℕ) :
    let L := 4*(H+N)+100
    ∃ r : ℕ, let t := 17+3^(H+5)*r
             2^L ∣ t ∧ 2^L ≤ t ∧ t < 2*2^L*3^(H+N+5) ∧
             3^N ∣ z+1+2^(g+1)*r := by
  let L := 4*(H+N)+100
  let A := 3^(H+5)
  let M := 3^N
  let P := A*M
  let Q := 2^L
  have pm : 0 < M := by dsimp [M]; positivity
  have pq : 0 < Q := by dsimp [Q]; positivity
  have ap : 17 < A := by
    dsimp [A]; rw [pow_add]; have p : 0 < 3^H := by positivity
    norm_num; omega
  have cp1 : (2^(g+1)).Coprime M := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨R,Rlt,hR⟩ := residue_for _ _ (z+1) pm cp1
  have power : P=3^(H+N+5) := by dsimp [P,A,M]; rw [←pow_add]; congr 1; omega
  have cp2 : P.Coprime Q := by rw [power]; exact ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  let b := 17+A*R
  obtain ⟨q,ql,hq⟩ := residue_for _ _ b pq cp2
  let r := R+M*(q+Q)
  let t := 17+A*r
  have form : t=b+P*q+Q*P := by dsimp [t,b,r,P]; ring
  have bsmall : b < P := by
    have le := Nat.mul_le_mul_left A (show R+1 ≤ M by omega)
    rw [mul_add,mul_one] at le
    dsimp [b,P]; omega
  have Ppos : 0 < P := by dsimp [P]; positivity
  have ub : b+P*q < Q*P := by
    have le := Nat.mul_le_mul_right P (show q+1 ≤ Q by omega)
    rw [add_mul,one_mul,mul_comm q P] at le; omega
  refine ⟨r,?_,?_,?_,?_⟩
  · change Q ∣ t
    rw [form]; exact dvd_add hq (dvd_mul_right _ _)
  · change Q ≤ t
    have le : Q ≤ Q*P := by simpa using Nat.mul_le_mul_left Q Ppos
    omega
  · change t < 2*Q*3^(H+N+5)
    rw [←power,form,show 2*Q*P=Q*P+Q*P by ring]; omega
  · change M ∣ z+1+2^(g+1)*r
    have eq : z+1+2^(g+1)*r=(z+1+2^(g+1)*R)+M*(2^(g+1)*(q+Q)) := by dsimp [r]; ring
    rw [eq]; exact dvd_add hR (dvd_mul_right _ _)

end CollatzConjecture.TriplingSparseUpperReceiver

namespace CollatzConjecture.TriplingSparseUpperReceiver
open Function TriplingSparseWitness TriplingSparseObstruction TriplingSparseLowerLabel
set_option maxHeartbeats 2500000

private theorem reserve (g : ℕ) :
    let N := 2*(g+24)
    2^N * 2^(g+24) ≤ 3^N := by
  have le := Nat.pow_le_pow_left (show 2^3 ≤ (3:ℕ)^2 by decide) (g+24)
  rw [←pow_mul,←pow_mul] at le
  dsimp only; rw [←pow_add]; convert le using 2 <;> omega

private theorem upper_at (k : ℕ) :
    shortcutStep^[3] (9*(10+144*k)-1)=6*(17+243*k)-1 := by
  have e := shortcutIterate_add_pow 3 89 (162*k)
  rw [show 9*(10+144*k)-1=89+2^3*(162*k) by omega,e,
    show shortcutStep^[3] 89=101 by decide,show shortcutSlope 3 89=9 by decide]; omega

private theorem certificate (k : ℕ) (hk : 1 ≤ k)
    (surv : ∀ i ≤ (39+576*k).size, 39+576*k ≤ shortcutStep^[i] (39+576*k)) :
    oorWitness (10+144*k) := by
  refine ⟨k-1,by omega,?_,?_⟩
  · have e := shortcutIterate_add_pow 2 39 (144*k)
    rw [show 615+576*(k-1)=39+2^2*(144*k) by omega,e,
      show shortcutStep^[2] 39=89 by decide,show shortcutSlope 2 39=9 by decide]; omega
  · rwa [show 615+576*(k-1)=39+576*k by omega]

private theorem cost (g N Z Y w t B : ℕ) (nform : N=2*(g+24))
    (ht : 0 < t) (shape : 27*B+2=16*t) (target : shortcutStep^[g] Z=6*t-1)
    (fz : Z+1=3^N*w) (fy : Y+1=2^N*w) : 196609*Y < B := by
  have init := half_bound g Z
  rw [target] at init
  have strict := Nat.mul_lt_mul_of_pos_left (show 6*t-1 < 6*t by omega) (show 0 < 2^g by positivity)
  have ineq : Z+1 ≤ 2^g*(6*t) := init.trans_lt strict
  have credit := Nat.mul_le_mul_right w (reserve g)
  change 2^(2*(g+24))*2^(g+24)*w ≤ 3^(2*(g+24))*w at credit
  rw [←nform,mul_comm (2^N) _,mul_assoc,←fy,←fz,pow_add] at credit
  have scaled : 2^g*(2^24*(Y+1)) ≤ 2^g*(6*t) := by rw [←mul_assoc]; exact credit.trans ineq
  have small := Nat.le_of_mul_le_mul_left scaled (show 0 < 2^g by positivity)
  omega

theorem upper_receiver (H : ℕ) :
    ∃ r k t L B Y D : ℕ, k=3^H*r ∧ t=17+243*k ∧ B=10+144*k ∧
      4*H+100 ≤ L ∧ 2^L ∣ t ∧ oorWitness B ∧
      0 < Y ∧ D ≤ 18*H+156 ∧ 196609*Y < B ∧
      shortcutStep^[D] Y=shortcutStep^[3] (9*B-1) ∧ 196609*shortcutStep^[81] B < B := by
  obtain ⟨g,z,cap,zp,F⟩ := inverse_prefix (H+6) 101 (by decide) (by decide)
  let N := 2*(g+24)
  let L := 4*(H+N)+100
  obtain ⟨r,div,lo,hi,cong⟩ := choose_parameter H g z N
  let k := 3^H*r
  let t := 17+3^(H+5)*r
  let B := 10+144*k
  change 2^L ∣ t at div
  change 2^L ≤ t at lo
  have ht : t=17+243*k := by dsimp [t,k]; rw [pow_add]; ring
  have p : 2^10 ≤ (2:ℕ)^L := Nat.pow_le_pow_right (by decide) (by clear * - L; dsimp [L]; omega)
  have hk : 1 ≤ k := by clear * - ht lo p; omega
  have shape : 27*B+2=16*t := by clear * - ht; dsimp [B]; omega
  have div77 : 2^77 ∣ t := dvd_trans (pow_dvd_pow _ (show 77 ≤ L by clear * - L; dsimp [L]; omega)) div
  have early : shortcutStep^[3] (9*B-1)=6*t-1 := ht.symm ▸ upper_at k
  let Z := z+2^(g+1)*r
  have eq : shortcutStep^[g] Z=6*t-1 := by
    change shortcutStep^[g] (z+2^(g+1)*r)=_
    rw [pow_succ,mul_assoc,F]
    have s : 3^(H+6)*(2*r)=6*(3^(H+5)*r) := by
      rw [show H+6=(H+5)+1 by rfl,pow_succ]; ring
    rw [s]; clear * - t; dsimp [t]; omega
  obtain ⟨w,hw⟩ := cong
  change z+1+2^(g+1)*r=3^N*w at hw
  have f : Z+1=3^N*w := by clear * - hw Z; dsimp [Z]; omega
  have wp : 0 < w := by
    clear * - f
    by_contra! h; rw [show w=0 by omega,mul_zero] at f; omega
  let Y := 2^N*w-1
  have yPos : 0 < Y := by
    have le : 2^1 ≤ (2:ℕ)^N := Nat.pow_le_pow_right (by decide) (by dsimp [N]; omega)
    have cmp : 2^N*1 ≤ 2^N*w := Nat.mul_le_mul_left _ wp
    clear * - cmp le Y; dsimp [Y]; omega
  have ySize : Y+1=2^N*w := Nat.sub_add_cancel (by positivity : 0 < 2^N*w)
  have towerY : shortcutStep^[N] Y=Z := by
    change shortcutStep^[N] (2^N*w-1)=_
    rw [tower _ _ wp,←f]; omega
  have price := cost g N Z Y w t B rfl (by dsimp [t]; positivity) shape eq f ySize
  have member := certificate k hk (survives (H+N) k t ht div hi)
  exact ⟨r,k,t,L,B,Y,g+N,rfl,ht,rfl,by clear * - L; dsimp [L]; omega,div,member,yPos,by clear * - cap N; dsimp [N]; omega,
    price,by rw [iterate_add_apply,towerY,eq,early],(first_label B t shape div77).1⟩

end CollatzConjecture.TriplingSparseUpperReceiver
