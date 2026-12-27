import Collatz.Community.Ledger.OriginalDirectSixRowsNow
import Collatz.Community.Ledger.OriginalInverseAffineTargetNow
import Collatz.Community.Ledger.PreparedDebtConstructiveNow

namespace CollatzConjecture.DirectJointCentreNow
open Function
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (W)
open CofactorIntegerRelayNow (M tower)
open OriginalDirectSixRowsNow (C X row six_prefix)
open OriginalInverseAffineTargetNow (affine_target)
open PreparedDebtConstructiveNow (S)
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

def A (r : Bool) : ℕ := if r then 35 else 481
def s (r : Bool) : ℕ := if r then 4 else 6
def m (r : Bool) : ℕ := if r then 12 else 347
def F (t : ℕ) : ℕ := 2^(a t+8)-3121

def lower : List Bool := [false,true,true,true,true,false,false,false]
def upper : List Bool := [false,true,true,false,true,false,false,true]

theorem suffix_lower {x y : ℕ} (eq : 81*x+130=256*y) :
    shortcutStep^[8] x=y := by
  have e : 3^lower.count true*x+S lower=2^lower.length*y := by
    change 81*x+130=256*y
    exact eq
  exact shortcutIterate_of_prescribedWord e

theorem suffix_upper {x y : ℕ} (eq : 81*x+266=256*y) :
    shortcutStep^[8] x=y := by
  have e : 3^upper.count true*x+S upper=2^upper.length*y := by
    change 81*x+266=256*y
    exact eq
  exact shortcutIterate_of_prescribedWord e

theorem centre (t : ℕ) : F t+49=256*B t := by
  have ha : 16 ≤ (2:ℕ)^a t := by
    have hp : (2:ℕ)^4 ≤ 2^a t := Nat.pow_le_pow_right (by decide) (by unfold a;omega)
    norm_num at hp
    exact hp
  have hpow : (2:ℕ)^(a t+8)=256*2^a t := by
    rw [pow_add]
    norm_num [mul_comm]
  have arith (x : ℕ) (hx : 16≤x) : 256*x-3121+49=256*(x-12) := by omega
  unfold F B
  rw [hpow]
  exact arith _ ha

/-- Whole compact phase, using the checked exact affine target lift. -/
theorem centre_phase (H : ℕ) :
    ∃ r : ℕ, 3^H ≤ r ∧ r < 2*3^H ∧
      ∀ v : ℕ, ∃ Q : ℕ, 0<Q ∧ F (r+3^H*v)=3^(H+2)*Q := by
  let w := (2:ℕ)^(a 0+8)
  have hu : w%3≠0 := by decide +kernel
  have hb : 9∣F 0 := by decide +kernel
  have hf0 : F 0+3121=w := by decide +kernel
  obtain ⟨j,hj,hit⟩ := affine_target 0 H w (F 0) 0 hu hb (by simp) (by positivity)
  let r := j+3^H
  refine ⟨r,by dsimp [r];omega,by dsimp [r];omega,?_⟩
  intro v
  let t := r+3^H*v
  have hdelta : 3^0*j+3^(0+H)*(1+v)=t := by dsimp [t,r];simp <;> ring
  have hbase : (2:ℕ)^(a t+8)=w*2^(66*t) := by
    have hexp : a t+8=(a 0+8)+66*t := by unfold a;omega
    change (2:ℕ)^(a t+8)=2^(a 0+8)*2^(66*t)
    rw [hexp,pow_add]
  have hlarge : 3121 < (2:ℕ)^(a t+8) := by
    have hp : (2:ℕ)^12 ≤ 2^(a t+8) :=
      Nat.pow_le_pow_right (by decide) (by unfold a;omega)
    norm_num at hp
    omega
  have hFt : F t+3121=(2:ℕ)^(a t+8) := Nat.sub_add_cancel (Nat.le_of_lt hlarge)
  have bal : 3^0*F t+w=3^0*F 0+w*2^(66*(3^0*j+3^(0+H)*(1+v))) := by
    rw [hdelta,←hbase]
    simp only [pow_zero,one_mul]
    omega
  obtain ⟨Q,hQ⟩ := hit v (F t) bal
  have e : F t=3^(H+2)*Q := by simpa using hQ
  refine ⟨Q,?_,e⟩
  by_contra! h
  have z : Q=0 := by omega
  rw [z,mul_zero] at e
  unfold F at e
  omega

/-- Attach the fixed row prefix and m halvings to an actual odd stretch. -/
theorem row_attach (r : Bool) (n D : ℕ) (hn : 1≤n) (hp : 0<D)
    (hd : 3^s r∣D) :
    ∃ z : ℕ,
      0<C r z ∧ C r z%576=row r ∧ C r z%9=1 ∧ W (C r z)=81000*C r z ∧
      X r z=2^m r*(D*2^n-1) ∧
      shortcutStep^[6+m r+n] (C r z)=D*3^n-1 := by
  let p := (3:ℕ)^s r
  let U := (2:ℕ)^m r
  let x := U*(D*2^n-1)
  have ha : A r ≤ U := by cases r <;> decide +kernel
  have root : p ∣ U+A r := by cases r <;> decide +kernel
  obtain ⟨b,hb⟩ := root
  obtain ⟨u,hu⟩ := hd
  have hD : 2≤D*2^n := by
    have h2 : (2:ℕ)^1≤2^n := Nat.pow_le_pow_right (by decide) hn
    norm_num at h2
    exact h2.trans (by simpa only [one_mul] using Nat.mul_le_mul_right (2^n) (show 1≤D by omega))
  have hx : x+U=U*(D*2^n) := by
    dsimp [x]
    calc
      _ = U*(D*2^n-1)+U*1 := by simp
      _ = U*((D*2^n-1)+1) := by rw [Nat.mul_add]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤D*2^n)]
  have hle : U≤x := by
    dsimp [x]
    simpa using Nat.mul_le_mul_left U (show 1≤D*2^n-1 by omega)
  let V := U*u*2^n
  have hV' : x+p*b=p*V+A r := by
    have he : x+U=p*V := by
      rw [hx,hu]
      dsimp [p,V]
      ring
    omega
  have hge : b≤V := by
    by_contra! bad
    have e := Nat.mul_lt_mul_of_pos_left bad (show 0<p by dsimp [p];positivity)
    omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hge
  have ex : x=A r+p*z := by rw [hz,Nat.mul_add] at hV';omega
  have geom : X r z=A r+p*z := by cases r <;> rfl
  have hX : X r z=x := geom.trans ex.symm
  obtain ⟨pos,res,unit,fee,pre⟩ := six_prefix r z
  have oddrun : shortcutStep^[n] (D*2^n-1)=D*3^n-1 := by
    rw [show D*2^n-1=M D n by rfl,tower D n hp]
  have half := shortcutIterate_two_pow_mul (m r) (D*2^n-1)
  refine ⟨z,pos,res,unit,fee,hX,?_⟩
  rw [show 6+m r+n=n+(m r+6) by omega,iterate_add_apply,iterate_add_apply,pre,hX]
  change shortcutStep^[n] (shortcutStep^[m r] (2^m r*(D*2^n-1)))=_
  rw [half,oddrun]

/-- The common centre yields two distinct exact-row constructions, with
the actual contacts and affine size identities (no tariff assumption). -/
theorem physical_pair (r : Bool) (t n h Q : ℕ) (hn : 1≤n) (hh : 2≤h)
    (hp : 0<Q) (f : F t=3^(n+h+s r+2)*Q) :
    ∃ zL zU : ℕ,
      (0<C r zL ∧ C r zL%576=row r ∧ C r zL%9=1 ∧ W (C r zL)=81000*C r zL) ∧
      (0<C r zU ∧ C r zU%576=row r ∧ C r zU%9=1 ∧ W (C r zU)=81000*C r zU) ∧
      X r zL=2^m r*((3^(h-2+s r)*Q)*2^n-1) ∧
      X r zU=2^m r*((3^s r*Q)*2^(n+h)-1) ∧
      shortcutStep^[14+m r+n] (C r zL)=B t ∧
      shortcutStep^[14+m r+n+h] (C r zU)=9*B t-1 := by
  let DL := (3:ℕ)^(h-2+s r)*Q
  let DU := (3:ℕ)^s r*Q
  have hDL : 3^s r∣DL := ⟨3^(h-2)*Q,by dsimp [DL];rw [pow_add];ring⟩
  have hDU : 3^s r∣DU := ⟨Q,rfl⟩
  obtain ⟨zL,lpos,lres,lu,lf,lX,lhit⟩ := row_attach r n DL hn (by dsimp [DL];positivity) hDL
  obtain ⟨zU,upos,ures,uu,uf,uX,uhit⟩ := row_attach r (n+h) DU (by omega) (by dsimp [DU];positivity) hDU
  have dl : 81*(DL*3^n)=F t := by
    rw [f]
    dsimp [DL]
    rw [show (81:ℕ)=3^4 by decide,show n+h+s r+2=4+(h-2+s r)+n by omega]
    simp only [pow_add]
    ring
  have du : 81*(DU*3^(n+h))=9*F t := by
    rw [f]
    dsimp [DU]
    rw [show n+h+s r+2=s r+(n+h)+2 by omega]
    simp only [pow_add]
    norm_num <;> ring
  have c := centre t
  have pL : 1≤DL*3^n := by
    have hpL : 0<DL*3^n := by dsimp [DL];positivity
    omega
  have pU : 1≤DU*3^(n+h) := by
    have hpU : 0<DU*3^(n+h) := by dsimp [DU];positivity
    omega
  have lb : 81*(DL*3^n-1)+130=256*B t := by omega
  have ub : 81*(DU*3^(n+h)-1)+266=256*(9*B t-1) := by
    have bp : 1≤B t := by omega
    omega
  refine ⟨zL,zU,⟨lpos,lres,lu,lf⟩,⟨upos,ures,uu,uf⟩,lX,uX,?_,?_⟩
  · rw [show 14+m r+n=8+(6+m r+n) by omega,iterate_add_apply,lhit]
    exact suffix_lower lb
  · rw [show 14+m r+n+h=8+(6+m r+(n+h)) by omega,iterate_add_apply,uhit]
    exact suffix_upper ub

#print axioms suffix_lower
#print axioms suffix_upper
#print axioms centre_phase
#print axioms row_attach
#print axioms physical_pair
end CollatzConjecture.DirectJointCentreNow
