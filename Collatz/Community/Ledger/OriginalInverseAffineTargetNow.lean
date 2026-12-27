import Collatz.Community.Ledger.OriginalInverseWeightedPhaseNow

namespace CollatzConjecture.OriginalInverseAffineTargetNow
open OriginalInverseWeightedPhaseNow
set_option maxHeartbeats 4000000

private theorem scaled {p k x y : ℕ} (hk : 0<k) :
    (k*x ≡ k*y [MOD k*p]) ↔ x ≡ y [MOD p] := by
  change (k*x)%(k*p)=(k*y)%(k*p) ↔ x%p=y%p
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
  constructor
  · exact Nat.eq_of_mul_eq_mul_left hk
  · intro e
    rw [e]

private theorem pow2_ge (k : ℕ) : k+1≤(2:ℕ)^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ];omega

private theorem add_multiple (p x z : ℕ) : (x+p*z) ≡ x [MOD p] := by
  change (x+p*z)%p=x%p
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (show p∣p*z from ⟨_,rfl⟩),Nat.add_zero,Nat.mod_mod]

private theorem extract {y x p : ℕ} (le : x≤y) (phase : y ≡ x [MOD p]) :
    ∃ z : ℕ, y=x+p*z := by
  have h : y%p=x%p := phase
  have e := Nat.mod_add_div y p
  have f := Nat.mod_add_div x p
  have hq : x/p≤y/p := Nat.div_le_div_right le
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hq
  rw [h,hz,Nat.mul_add] at e
  exact ⟨z,by omega⟩

/-- Compact exact affine target compiler. The positive numerator
w*2^(66*delta) plus a possibly signed constant is represented by a
cleared identity. No large inverse-even offset and no Nat truncation.

Here scale=3^q, base=2^(n+1)*G(r), A=Arow*3^n, H=n+o.
Every subsequent actual parameter G satisfying the cleared identity
has the exact nonnegative target suffix. -/
theorem affine_target (q H w base A : ℕ)
    (hu : w%3≠0) (hb : 9∣base) (ha : 9∣A) (size : A<9*3^H) :
    ∃ j : ℕ, j<3^H ∧
      ∀ v G : ℕ,
        let delta := 3^q*j+3^(q+H)*(1+v)
        3^q*G+w=3^q*base+w*2^(66*delta) →
        ∃ z : ℕ, G=A+3^(H+2)*z := by
  let Q := q+H
  let scale := (3:ℕ)^q
  let P := (3:ℕ)^Q
  let M := (3:ℕ)^(Q+2)
  let p := (3:ℕ)^(q+2)
  have hp : p=scale*9 := by dsimp [p,scale];rw [pow_add];norm_num
  have hP : P=scale*3^H := by dsimp [P,Q,scale];rw [pow_add]
  have hM : M=scale*3^(H+2) := by
    dsimp [M,scale,Q];rw [show q+H+2=q+(H+2) by omega,pow_add]
  have hMp : M=p*3^H := by
    dsimp [M,p,Q];rw [show q+H+2=q+2+H by omega,pow_add]
  have scl : scale≤M := by
    dsimp [scale,M,Q]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let target := w+scale*A+(M-scale)*base
  have bal : target+scale*base=w+scale*A+M*base := by
    have e : (M-scale)*base+scale*base=M*base := by
      rw [←Nat.add_mul,Nat.sub_add_cancel scl]
    dsimp [target]
    omega
  have ab : scale*A ≡ 0 [MOD p] := by
    obtain ⟨a,ha⟩ := ha
    change (scale*A)%p=0%p
    rw [Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd ⟨a,by rw [ha,hp];ring⟩
  have bb : scale*base ≡ 0 [MOD p] := by
    obtain ⟨b,hb⟩ := hb
    change (scale*base)%p=0%p
    rw [Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd ⟨b,by rw [hb,hp];ring⟩
  have Mb : M*base ≡ 0 [MOD p] := by
    change (M*base)%p=0%p
    rw [Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd ⟨3^H*base,by rw [hMp];ring⟩
  have coarse' : target+scale*base ≡ w+scale*base [MOD p] := by
    rw [bal]
    have h := ((Nat.ModEq.refl w).add ab).add Mb
    have h' := (Nat.ModEq.refl w).add bb
    simpa only [add_zero] using h.trans h'.symm
  have coarse : w ≡ target [MOD 3^(q+2)] := (Nat.ModEq.add_right_cancel' (scale*base) coarse').symm
  obtain ⟨j,jlt,hit⟩ := weighted_lift q H w target hu coarse
  refine ⟨j,jlt,?_⟩
  intro v G
  let delta := 3^q*j+P*(1+v)
  change scale*G+w=scale*base+w*2^(66*delta) → ∃ z : ℕ, G=A+3^(H+2)*z
  intro e
  have per : w*2^(66*delta) ≡ target [MOD M] := by
    dsimp [delta,P,M]
    exact weighted_progression Q w target (3^q*j) (1+v) (by simpa only [Q,Nat.mul_assoc] using hit)
  have next : scale*G+w ≡ scale*A+w [MOD M] := calc
    _ = scale*base+w*2^(66*delta) := e
    _ ≡ scale*base+target [MOD M] := (Nat.ModEq.refl _).add per
    _ = w+scale*A+M*base := by rw [add_comm (scale*base) target,bal]
    _ ≡ w+scale*A [MOD M] := add_multiple _ _ _
    _ = _ := add_comm _ _
  have residue : G ≡ A [MOD 3^(H+2)] := by
    have hh := Nat.ModEq.add_right_cancel' w next
    rw [hM] at hh
    exact (scaled (show 0<scale by dsimp [scale];positivity)).1 hh
  have dge : P≤delta := by
    dsimp [delta]
    rw [Nat.mul_add,mul_one]
    omega
  have hpow : 1+66*P≤(2:ℕ)^(66*delta) := by
    have h := pow2_ge (66*delta)
    omega
  have wpos : 1≤w := by omega
  have lower := Nat.mul_le_mul_left w hpow
  rw [Nat.mul_add,mul_one] at lower
  have lower' : 66*P≤w*(66*P) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (66*P) wpos
  have bnd : 66*P ≤ scale*G := by omega
  have A' : scale*A≤66*P := calc
    _ ≤ scale*(9*3^H) := Nat.mul_le_mul_left _ size.le
    _ = 9*P := by rw [hP];ring
    _ ≤ _ := by omega
  have ge : A≤G := by
    by_contra! bad
    have lt := Nat.mul_lt_mul_of_pos_left bad (show 0<scale by dsimp [scale];positivity)
    omega
  exact extract ge residue

#print axioms affine_target
end CollatzConjecture.OriginalInverseAffineTargetNow
