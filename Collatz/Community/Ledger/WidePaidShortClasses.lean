import Mathlib
import Collatz.Community.Ledger.WidePaidEnumeration

/-! The two ternary phase strides and the maximal number of actual parents in one prefix class. -/
namespace CollatzConjecture.WidePaidShortClasses
open Finset WidePaidProgression WidePaidEnumeration

/-- All parent indices use the same initial ternary phase for both possible predecessors. -/
theorem center_phases {m : ℕ} (hm : 1 ≤ m) : ∃ u : ℕ, ∀ t : ℕ,
    let B := parent m (term m t)
    let v := u+2^(1000*m+110)*t
    6*B-1 = 32+3^(10*m)*v ∧ 2*(9*B-1) = 97+3^(10*m)*(3*v) := by
  have congruence := (address hm (first_spec m).2.2).2
  have large : 32 ≤ 6*parent m (first m)-1 := by unfold parent; omega
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' large).mp congruence.symm
  refine ⟨u,?_⟩
  intro t B v
  have scale : 6*stride m = 3^(10*m)*2^(1000*m+110) := by
    have split : 10*m = (10*m-1)+1 := by omega
    unfold stride
    conv_rhs => rw [split, pow_succ, show 1000*m+110=1000*m+109+1 by ring,pow_succ]
    ring
  have first : 6*parent m (first m)-1 = 32+3^(10*m)*u := by omega
  have result : 6*B-1 = 32+3^(10*m)*v := by
    dsimp [B,v]
    rw [parent_at hm, Nat.mul_add, ← Nat.mul_assoc, scale, Nat.mul_add, ← Nat.mul_assoc]
    omega
  exact ⟨result,by rw [show 3^(10*m)*(3*v)=3*(3^(10*m)*v) by ring]; dsimp [B] at result ⊢; unfold parent at result ⊢; omega⟩


private theorem class_size {N M : ℕ} (V : Finset ℕ) (hM : 0 < M) (room : M ≤ N)
    (inside : ∀ t ∈ V, t < N) (same : ∀ i ∈ V, ∀ j ∈ V, i ≡ j [MOD M]) :
    V.card*M ≤ 2*N := by
  have inj : Set.InjOn (fun i : ℕ => i/M) V := by
    intro i hi j hj eqn
    have eqmod : i%M = j%M := same i hi j hj
    have ei := Nat.mod_add_div i M
    have ej := Nat.mod_add_div j M
    change i/M = j/M at eqn
    rw [eqn,eqmod] at ei
    omega
  have count : V.card ≤ (range (N/M+1)).card := Finset.card_le_card_of_injOn (fun i => i/M) (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (inside i hi).le))) inj
  rw [card_range] at count
  have bound := Nat.mul_le_mul_right M count
  rw [Nat.add_mul,Nat.one_mul] at bound
  exact bound.trans ((Nat.add_le_add (Nat.div_mul_le_self ..) room).trans_eq (by ring))

/-- The stride is coprime to the ternary modulus except for at most one factor of three. -/
theorem multiplicity {N b s A z c u r : ℕ} (V : Finset ℕ) (coef : c=1 ∨ c=3)
    (period : 3^b ≤ N) (inside : ∀ i ∈ V, i < N)
    (pull : ∀ i ∈ V, z+2^s*(c*(u+2^A*i)) ≡ r [MOD 3^b]) :
    V.card * 3^b ≤ 6*N := by
  have same (i : ℕ) (hi : i ∈ V) (j : ℕ) (hj : j ∈ V) : i ≡ j [MOD 3^(b-1)] := by
    have cg := (pull i hi).trans (pull j hj).symm
    have cop : Nat.Coprime (3^b) (2^s) := (by decide : Nat.Coprime 3 2).pow ..
    have reduced := (Nat.ModEq.add_left_cancel' z cg).cancel_left_of_coprime cop
    have three : 3*(u+2^A*i) ≡ 3*(u+2^A*j) [MOD 3^b] := by
      rcases coef with rfl | rfl
      · simpa only [one_mul] using reduced.mul_left 3
      · exact reduced
    have cut : u+2^A*i ≡ u+2^A*j [MOD 3^(b-1)] := by
      cases b with
      | zero => change _ % 1 = _ % 1; rw [Nat.mod_one,Nat.mod_one]
      | succ b =>
        change _ ≡ _ [MOD 3^b]
        exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (by simpa only [pow_succ' 3] using three)
    exact (Nat.ModEq.add_left_cancel' u cut).cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow ..)
  have le := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.sub_le b 1)
  have packed := class_size V (by positivity) (le.trans period) inside same
  have factor : 3^b ≤ 3^(b-1)*3 := by cases b with
    | zero => decide
    | succ b => exact (pow_succ (3:ℕ) b).le
  calc
    V.card*3^b ≤ V.card*(3^(b-1)*3) := Nat.mul_le_mul_left _ factor
    _ = (V.card*3^(b-1))*3 := (Nat.mul_assoc ..).symm
    _ ≤ (2*N)*3 := Nat.mul_le_mul_right _ packed
    _ = 6*N := by ring

#print axioms center_phases
#print axioms multiplicity

end CollatzConjecture.WidePaidShortClasses
