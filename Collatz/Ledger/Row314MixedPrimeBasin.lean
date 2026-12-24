import Collatz.Ledger.Row314PrepaidReturns
import Mathlib.Data.Nat.ChineseRemainder

namespace CollatzConjecture.Row314MixedPrimeBasin

open Row314SmallerTransfers (Meets)
open Row314BatchRationalReturns (Returns arm)
open private gain from Collatz.Ledger.Row314PrepaidReturns

set_option maxRecDepth 30000
set_option exponentiation.threshold 3000

theorem anchors : Returns 1 82 69 2 1 ∧ Returns 217 (-937) 0 9 6 := by decide +kernel

private theorem upper_laps (K : ℕ) : ∃ m : ℕ,
    (10*K)*2^(9*m)<3^(6*m) ∧ (2:ℕ)^(9*m) ≡ 3^(6*m) [MOD 217] := by
  let h := 10*K+1
  let A : ℕ := 2^(9*180)
  let B : ℕ := 3^(6*180)
  have double : 2*A≤B := by decide +kernel
  have residue : A ≡ B [MOD 217] := by decide +kernel
  have start : 10*K<2^h := (Nat.lt_two_pow_self (n:=h)).trans_le' (by dsimp [h]; omega)
  have size : 10*K*A^h<B^h := calc
    _ < 2^h*A^h := Nat.mul_lt_mul_of_pos_right start (by dsimp [A]; positivity)
    _ = (2*A)^h := (mul_pow ..).symm
    _ ≤ B^h := Nat.pow_le_pow_left double _
  refine ⟨180*h,?_,?_⟩
  · simpa only [A,B,←pow_mul,Nat.mul_assoc] using size
  · simpa only [A,B,←pow_mul,Nat.mul_assoc] using residue.pow h

private theorem offset {g b : ℕ} (bp : 0<b) (cop : Nat.Coprime g b) :
    ∃ v w : ℕ, 1986+g*v=b*w := by
  let r := Nat.chineseRemainder cop 0 (1986*(b-1))
  obtain ⟨v,hv⟩ := Nat.modEq_zero_iff_dvd.mp r.property.1
  have h := r.property.2.add_left 1986
  have e : 1986+1986*(b-1)=1986*b := by omega
  rw [hv,e] at h
  exact ⟨v,Nat.modEq_zero_iff_dvd.mp
    (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left b 1986)))⟩

private theorem low_cost {K F D V : ℕ} (vp : 0<V) (fp : 0<F) (room : (83*K)*F<D) :
    K*(82+F*V)<82+D*V := by
  have lower : K*82+K*F≤(83*K)*F := by
    have h := Nat.le_mul_of_pos_right (82*K) fp
    nlinarith only [h]
  have h := Nat.mul_lt_mul_of_pos_right (lower.trans_lt room) vp
  have head := Nat.le_mul_of_pos_right (K*82) vp
  rw [Nat.add_mul] at h
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega

private theorem low (K n v : ℕ) (vp : 0<v) (room : (83*K)*3^n<2^(2*n)) :
    let x := 82+576*(2^(69+2*n)*v)
    ∃ l : ℕ, 0<l ∧ Meets x l ∧ K*l<x := by
  let V := 576*v
  let l := 82+2^69*(3^n*V)
  let x := 82+576*(2^(69+2*n)*v)
  have loop : Returns 1 82 69 (2*n) n := by
    simpa only [one_mul] using Row314RationalLoopPowers.repeated anchors.1 n
  have hit : Meets x l := arm (t:=(V:ℤ)) (by decide : (1:ℤ)%2=1) loop
    (by dsimp only [x,V]; push_cast; ring) (by dsimp only [l]; push_cast; ring)
  have fit := low_cost (V:=2^69*V) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (by decide) vp))
    (Nat.pow_pos (by decide : 0<3)) room
  refine ⟨l,Nat.add_pos_left (by decide : 0<82) _,hit,?_⟩
  simpa only [l,x,V,pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using fit

private theorem high {K m x w : ℕ} (xp : 4<x) (wp : 1154≤w)
    (room : (10*K)*2^(9*m)<3^(6*m)) (residue : (2:ℕ)^(9*m) ≡ 3^(6*m) [MOD 217])
    (start : 217*(9*x-1)+937=3^(6*m)*w) :
    ∃ u : ℕ, 0<u ∧ Meets (9*x-1) u ∧ K*u<x := by
  let A : ℕ := 2^(9*m)
  let B : ℕ := 3^(6*m)
  have rhs : B*w%217=937%217 := by rw [←start]; omega
  have modA : A*w%217=937%217 := (residue.mul_right w).trans rhs
  have aw := Nat.le_mul_of_pos_left w (Nat.two_pow_pos (9*m))
  change w≤A*w at aw
  let u := (A*w)/217-4
  have up : 0<u := by dsimp only [u]; omega
  have lift : 217*u+937=A*w := by dsimp only [u]; omega
  have hloop : Returns 217 (-937) 0 (9*m) (6*m) := Row314RationalLoopPowers.repeated anchors.2 m
  have meet : Meets u (9*x-1) := by
    apply arm (t:=(w:ℤ)) (by decide) hloop
    · have := congrArg (fun n : ℕ => (n:ℤ)) lift
      push_cast at this
      rw [Nat.zero_add]
      dsimp only [A] at this
      push_cast at this
      linarith only [this]
    · have := congrArg (fun n : ℕ => (n:ℤ)) start
      push_cast at this
      change (217:ℤ)*((9*x-1:ℕ):ℤ)= -937+2^0*(3^(6*m)*(w:ℤ))
      linarith only [this]
  have bound := Nat.mul_le_mul_right w room.le
  change ((10*K)*A)*w≤B*w at bound
  rw [Nat.mul_assoc,←lift,←start] at bound
  have scaled : 2170*(K*u)≤217*(9*x-1)+937 := calc
    _ ≤ (10*K)*(217*u+937) := by nlinarith only [Nat.zero_le K]
    _ ≤ _ := bound
  obtain ⟨i,j,eq⟩ := meet
  exact ⟨u,up,⟨j,i,eq.symm⟩,by omega⟩

/-- For every prescribed compression ratio, the ambient height-one
    progression has an infinite subclass on which the two arms compress at
    independent rational centers and independent clocks. -/
theorem progression (K : ℕ) (_positive : 0<K) :
    ∃ t₀ q : ℕ, 0<q ∧ ∀ z : ℕ,
      let x := 82+576*(t₀+q*z)
      ∃ l u : ℕ, 0<l ∧ 0<u ∧ Meets x l ∧ Meets (9*x-1) u ∧ K*l<x ∧ K*u<x := by
  obtain ⟨n,lg⟩ := gain (83*K)
  obtain ⟨m,ug,res⟩ := upper_laps K
  let D : ℕ := 2^(69+2*n)
  let B : ℕ := 3^(6*m)
  let g := 13888*D
  have dp : 0<D := Nat.two_pow_pos _
  have bp : 0<B := Nat.pow_pos (by decide)
  have gp : 0<g := Nat.mul_pos (by decide) dp
  have cop : Nat.Coprime g B :=
    ((by decide : Nat.Coprime 13888 3).mul_left
      ((by decide : Nat.Coprime 2 3).pow_left (69+2*n))).pow_right (6*m)
  obtain ⟨v₀,w₀,cong⟩ := offset bp cop
  refine ⟨D*(v₀+B*1154),D*B,Nat.mul_pos dp bp,?_⟩
  intro z
  let v := v₀+B*(1154+z)
  let w := 81*(w₀+g*(1154+z))
  let x := 82+576*(D*v)
  have vp : 0<v := Nat.add_pos_right _ (Nat.mul_pos bp (by omega))
  have wp : 1154≤w := by
    have h := Nat.le_mul_of_pos_left (1154+z) gp
    dsimp only [w]
    omega
  have xeq : 82+576*(D*(v₀+B*1154)+(D*B)*z)=x := by dsimp only [x,v]; ring
  rw [xeq]
  have spec : 1986+g*v=B*(w₀+g*(1154+z)) := by
    dsimp only [v]
    linear_combination cong
  have start : 217*(9*x-1)+937=B*w := by
    have xp : 0<x := Nat.add_pos_left (by decide : 0<82) _
    have e : 217*(9*x-1)+937=81*(1986+g*v) := by
      have h : 9*x-1+1=9*x := by omega
      dsimp only [x,g] at h ⊢
      rw [Nat.mul_assoc 13888 D v]
      omega
    rw [e,spec]
    dsimp only [w]
    ring
  obtain ⟨l,lp,lmeet,lprice⟩ := low K n v vp lg
  obtain ⟨u,up,umeet,uprice⟩ := high (x:=x) (by dsimp only [x]; omega) wp ug res start
  exact ⟨l,u,lp,up,lmeet,umeet,lprice,uprice⟩

#print axioms anchors
#print axioms progression
end CollatzConjecture.Row314MixedPrimeBasin
