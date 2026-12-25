import Collatz.Community.Ledger.OriginalInverseAdaptiveRootNow
import Collatz.Community.Ledger.ShortcutBasics

namespace CollatzConjecture.BoundedActualInversePrefixNow
open Function TriplingNineStackedThree
set_option maxHeartbeats 4000000

private theorem unit_table : ∀ r : Fin 9, r.val%3 ≠ 0 →
    ∃ j : Fin 5, 0 < j.val ∧
      ((2:ℕ)^j.val*r.val%9=4 ∨ (2:ℕ)^j.val*r.val%9=7) := by decide

/-- There is an actual odd inverse followed by at most three
halvings giving a positive unit predecessor of any positive unit.
The finite table is of six abstract residues, not of grades. -/
theorem one_inverse (y : ℕ) (hy : 0 < y) (hu : y%3 ≠ 0) :
    ∃ j x : ℕ, 0 < j ∧ j ≤ 4 ∧ 0 < x ∧ x%3 ≠ 0 ∧ 3*x+1=2^j*y := by
  let r : Fin 9 := ⟨y%9,Nat.mod_lt _ (by decide)⟩
  have hru : r.val%3 ≠ 0 := by dsimp [r];omega
  obtain ⟨j,hj,hr⟩ := unit_table r hru
  have jlt := j.isLt
  let v := (2:ℕ)^j.val*y
  have vmod : v%9=4 ∨ v%9=7 := by
    have h : v%9=((2:ℕ)^j.val*r.val)%9 := by
      dsimp [v,r]
      rw [Nat.mul_mod (2^j.val) y 9,Nat.mul_mod (2^j.val) (y%9) 9,Nat.mod_mod]
    rw [h]
    exact hr
  let x := (v-1)/3
  have hx : 3*x+1=v := by dsimp [x];omega
  have xp : 0 < x := by dsimp [x];omega
  have xu : x%3 ≠ 0 := by omega
  exact ⟨j.val,x,hj,by omega,xp,xu,hx⟩

/-- Any actual cleared inverse-odd factor identity realizes its
whole forward block. No divisibility or positivity guess. -/
theorem inverse_block (x y j : ℕ) (hj : 0 < j)
    (bal : 3*x+1=2^j*y) : shortcutStep^[j] x=y := by
  let k := j-1
  have hk : j=k+1 := by dsimp [k];omega
  rw [hk,pow_succ] at bal
  have eq : 3*x+1=2*(2^k*y) := calc
    _ = 2^k*2*y := bal
    _ = _ := by ring
  have hx : x%2 ≠ 0 := by omega
  have ho : shortcutStep x=2^k*y := by
    exact shortcutStep_eq_iff.mpr (Or.inr ⟨by omega,eq⟩)
  rw [hk,iterate_add_apply]
  change shortcutStep^[k] (shortcutStep x)=y
  rw [ho]
  exact shortcutIterate_two_pow_mul k y

/-- A fixed p-odd inverse prefix, K<=4p, works on an entire
ternary parameter family. The exposed affine increment is exact;
we never reconstruct a parity word or grade table. -/
theorem whole_prefix_with_carry (p y : ℕ) (hy : 0 < y) (hu : y%3 ≠ 0) :
    ∃ K S x : ℕ, p ≤ K ∧ K ≤ 4*p ∧ 0 < x ∧ x%3 ≠ 0 ∧
      3^p*x+S=2^K*y ∧ S ≤ 2^K*3^p ∧
      ∀ v : ℕ,
        shortcutStep^[K] (x+2^K*9*v)=y+3^(p+2)*v ∧
        3^p*(x+2^K*9*v)+S=2^K*(y+3^(p+2)*v) := by
  induction p generalizing y with
  | zero =>
      refine ⟨0,0,y,by omega,by omega,hy,hu,by simp,by simp,?_⟩
      intro v
      simp <;> rfl
  | succ p ih =>
      obtain ⟨j,z,hj,hj4,zp,zu,bal⟩ := one_inverse y hy hu
      obtain ⟨K,S,x,hK,hK4,xp,xu,aff,hS,word⟩ := ih z zp zu
      have hbal : 3^(p+1)*x+(3*S+2^K)=2^(K+j)*y := calc
        _ = 3*(3^p*x+S)+2^K := by rw [pow_succ];ring
        _ = 3*(2^K*z)+2^K := by rw [aff]
        _ = 2^K*(3*z+1) := by ring
        _ = _ := by rw [bal,pow_add];ring
      have hjpow : (2:ℕ) ≤ 2^j := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) hj
      have hp : 1 ≤ (3:ℕ)^(p+1) := Nat.pow_pos (by decide)
      have hs1 : 3*S ≤ 2^K*3^(p+1) := calc
        _ ≤ 3*(2^K*3^p) := Nat.mul_le_mul_left _ hS
        _ = _ := by rw [pow_succ];ring
      have hs2 : 2^K ≤ 2^K*3^(p+1) := by
        simpa only [mul_one] using Nat.mul_le_mul_left (2^K) hp
      have hcarry : 3*S+2^K ≤ 2^(K+j)*3^(p+1) := calc
        _ ≤ 2^K*3^(p+1)+2^K*3^(p+1) := Nat.add_le_add hs1 hs2
        _ = (2^K*2)*3^(p+1) := by ring
        _ ≤ (2^K*2^j)*3^(p+1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hjpow)
        _ = _ := by rw [pow_add (2:ℕ) K j]
      refine ⟨K+j,3*S+2^K,x,by omega,by omega,xp,xu,hbal,hcarry,?_⟩
      intro v
      obtain ⟨hit,_⟩ := word (2^j*v)
      have e : x+2^(K+j)*9*v=x+2^K*9*(2^j*v) := by rw [pow_add];ring
      have hinv : 3*(z+3^(p+2)*(2^j*v))+1=2^j*(y+3^(p+1+2)*v) := calc
        _ = (3*z+1)+3*(3^(p+2)*(2^j*v)) := by ring
        _ = _ := by rw [bal,show p+1+2=p+2+1 by omega,pow_succ];ring
      have whole : shortcutStep^[K+j] (x+2^(K+j)*9*v)=y+3^(p+1+2)*v := by
        rw [e,show K+j=j+K by omega,iterate_add_apply,hit]
        exact inverse_block _ _ j hj hinv
      refine ⟨whole,?_⟩
      calc
        _ = (3^(p+1)*x+(3*S+2^K))+3^(p+1)*(2^(K+j)*9*v) := by ring
        _ = _ := by
          rw [hbal,show p+1+2=(p+1)+2 by omega,pow_add (3:ℕ) (p+1) 2]
          norm_num <;> ring

/-- Original interface, a consequence of the strengthened carry certificate. -/
theorem whole_prefix (p y : ℕ) (hy : 0 < y) (hu : y%3 ≠ 0) :
    ∃ K S x : ℕ, p ≤ K ∧ K ≤ 4*p ∧ 0 < x ∧ x%3 ≠ 0 ∧
      3^p*x+S=2^K*y ∧
      ∀ v : ℕ,
        shortcutStep^[K] (x+2^K*9*v)=y+3^(p+2)*v ∧
        3^p*(x+2^K*9*v)+S=2^K*(y+3^(p+2)*v) := by
  obtain ⟨K,S,x,hK,hK4,hx,hu',hbal,_,hword⟩ := whole_prefix_with_carry p y hy hu
  exact ⟨K,S,x,hK,hK4,hx,hu',hbal,hword⟩

private theorem short_even_table : ∀ r : Fin 9, r.val%3 ≠ 0 →
    ∃ m : Fin 6, (2^m.val*r.val+1)%9=0 := by decide

/-- Final bounded even offset can make x+1 divisible by9. -/
theorem short_even (x : ℕ) (hu : x%3 ≠ 0) :
    ∃ m : ℕ, m ≤ 5 ∧ (9:ℕ)∣2^m*x+1 := by
  let r : Fin 9 := ⟨x%9,Nat.mod_lt _ (by decide)⟩
  obtain ⟨m,hm⟩ := short_even_table r (by dsimp [r];omega)
  have mlt := m.isLt
  refine ⟨m.val,by omega,Nat.dvd_of_mod_eq_zero ?_⟩
  have e : (2^m.val*x+1)%9=(2^m.val*r.val+1)%9 := by
    dsimp [r]
    rw [Nat.add_mod,Nat.add_mod (2^m.val*(x%9)) 1 9,
      Nat.mul_mod (2^m.val) x 9,Nat.mul_mod (2^m.val) (x%9) 9,Nat.mod_mod]
  rw [e]
  exact hm

#print axioms one_inverse
#print axioms inverse_block
#print axioms whole_prefix_with_carry
#print axioms whole_prefix
#print axioms short_even
end CollatzConjecture.BoundedActualInversePrefixNow
