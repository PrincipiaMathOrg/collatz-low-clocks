import Collatz.Community.Ledger.PureDirectPrefixPolicy

namespace CollatzConjecture.PureDirectDyadicRefinement
open Function PureDirectArbitraryShrink
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

private theorem select_phase (P D r u : ℕ) (hP : 0<P)
    (hc : Nat.Coprime P D) (hu : u<P) :
    ∃ q : ℕ, q<P ∧ (r+D*q)%P=u := by
  let e (i : Fin P) : Fin P := ⟨(D*(i:ℕ)+r)%P,Nat.mod_lt _ hP⟩
  have hi : Function.Injective e := by
    intro x y hxy
    have hm : Nat.ModEq P (D*(x:ℕ)+r) (D*(y:ℕ)+r) := congrArg Fin.val hxy
    have he := (Nat.ModEq.add_right_cancel' r hm).cancel_left_of_coprime hc
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using he)
  obtain ⟨i,he⟩ := ((Finite.injective_iff_bijective).1 hi).2 (⟨u,hu⟩ : Fin P)
  have hm : (D*(i:ℕ)+r)%P=u := congrArg Fin.val he
  exact ⟨i,i.isLt,by rw [add_comm];exact hm⟩

private theorem add_multiple_mod (x D s M : ℕ) (hd : M∣D) :
    (x+D*s)%M=x%M := by
  have hz : (D*s)%M=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd s)
  rw [Nat.add_mod,hz,Nat.add_zero,Nat.mod_mod]

/-- Refine the direct two-arm packet within an arbitrary dyadic grade
phase, at arbitrary precision, without increasing its direct clock
or decreasing its shrink. The same H and O work for all phases.
No search or choice of new packet is needed. -/
theorem every_phase (j m N R : ℕ) (hN : 0<N)
    (hc3 : Nat.Coprime N 3) (hc2 : Nat.Coprime N 2) :
    ∃ H O : ℕ, H≤252+29*j ∧ O≤161+19*j ∧ 9∣3^O ∧
      ∀ u : ℕ, u<2^m → ∃ t₀ : ℕ, ∀ v : ℕ,
        let t := t₀+3^O*N*2^m*v
        2^m≤t ∧ t%2^m=u ∧ t%9=R%9 ∧ t%N=R%N ∧
          ∃ C : ℕ,
          let B := parent t
          0<C ∧ 2^(3+j)*C<B ∧ C%9=1 ∧
          EvenCoverActualParent.W C=81000*C ∧
          EvenCoverActualParent.W C<EvenCoverActualParent.W B ∧
          shortcutStep^[H] C=B ∧
          shortcutStep^[H] (9*C-1)=9*B-1 := by
  obtain ⟨H,O,r,hH,hO,hr9,hrN,hd9,hp⟩ :=
    PureDirectPrefixPolicy.every_residue_sharp j N R hN hc3
  let P := (2:ℕ)^m
  let D := (3:ℕ)^O*N
  have hP : 0<P := by dsimp [P];positivity
  have hD : 0<D := by dsimp [D];positivity
  have hc : Nat.Coprime P D := by
    dsimp [P,D]
    exact (((show Nat.Coprime 2 3 by decide).pow_left m).pow_right O).mul_right
      (hc2.symm.pow_left m)
  refine ⟨H,O,hH,hO,hd9,?_⟩
  intro u hu
  obtain ⟨q,hq,hqmod⟩ := select_phase P D r u hP hc hu
  let t₀ := r+D*(q+P)
  refine ⟨t₀,?_⟩
  intro v
  let t := t₀+D*P*v
  have ht : t=r+D*(q+P+P*v) := by dsimp [t,t₀];ring
  have hhead : P≤t := by
    have h := Nat.mul_le_mul_right (q+P+P*v) (show 1≤D by omega)
    rw [ht]
    omega
  have he : t=(r+D*q)+(D*P)*(1+v) := by dsimp [t,t₀];ring
  have hdp : P∣D*P := dvd_mul_left P D
  have hphase : t%P=u := by rw [he,add_multiple_mod _ _ _ _ hdp,hqmod]
  have hD9 : 9∣D := dvd_mul_of_dvd_left hd9 _
  have hDN : N∣D := dvd_mul_left N _
  have h9 : t%9=R%9 := by rw [ht,add_multiple_mod _ _ _ _ hD9,hr9]
  have hN' : t%N=R%N := by rw [ht,add_multiple_mod _ _ _ _ hDN,hrN]
  change P≤t ∧ t%P=u ∧ t%9=R%9 ∧ t%N=R%N ∧ _
  refine ⟨hhead,hphase,h9,hN',?_⟩
  have ht' : t₀+3^O*N*2^m*v=r+3^O*N*(q+P+P*v) := ht
  rw [ht']
  exact hp (q+P+P*v)

#print axioms every_phase
end CollatzConjecture.PureDirectDyadicRefinement
