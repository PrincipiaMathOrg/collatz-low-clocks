import Collatz.Community.Ledger.OriginalPostExitSparseMargin

/-! # Stopping obstructions on the original positive-center phase

At the height of the certified residual meeting examples, no strict return at
center 35 belongs to either historical domain. Independently of the height, a
longer pump keeps the input large after an earlier prefix has already forced
an original source drop and funded both historical arms.
-/

namespace CollatzConjecture.OriginalPostExitSparseExclusion

open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OriginalPairSparseInheritance (B Z coordinates)
open OriginalGapTwoMeetingDescent (physical)
open OriginalPostExitOriginalChild (child physical_class)
open OriginalPostExitSparseHorizon (sparse_parameter residual_parameter)
open OriginalPostExitSparseMargin (cofactor_positive shortLaps short_rate price_rate prefix_price surplus)

private theorem parameter_bound {g L u w v : ℕ} (mass : physical u+3=2^(g+3)*w)
    (near : 3^(g+1)*w=35+2^26*(4^L*v)) (price : 10*child L v<Z u)
    (live : S (B u) ∨ Residual4 (B u)) : 256*u<2^g*(2^26*4^L) := by
  rcases live with live | live
  · exact sparse_parameter mass near price live
  · have bound := residual_parameter mass near price live
    omega

private theorem fourteen_minimum {u w L v : ℕ} (mass : physical u+3=2^14*w)
    (near : 3^12*w=35+2^26*(4^L*v)) (price : 10*child L v<Z u) : 20≤L := by
  by_contra! short
  have impossible := (price_rate (g:=11) mass near price).1
  interval_cases L <;> revert impossible <;> decide +kernel

private theorem before_period {u p : ℕ} (small : 256*u<p) : u<p := by omega

/-- For the height of the explicit simultaneous sparse and residual examples,
all strict children at this center lie outside both published domains. -/
theorem height_fourteen {u w L v : ℕ} (mass : physical u+3=2^14*w)
    (near : 3^12*w=35+2^26*(4^L*v)) (price : 10*child L v<Z u) :
    ¬ S (B u) ∧ ¬ Residual4 (B u) := by
  have lower := fourteen_minimum mass near price
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lower
  let t:=4^d*v
  have cut : 3^12*w=35+2^26*(4^20*t) := near.trans (by dsimp only [t];rw [pow_add];ring)
  have firstPrice := prefix_price (g:=11) mass cut (by decide +kernel)
  have absent : ¬ (S (B u) ∨ Residual4 (B u)) := by
    intro old
    have bound := parameter_bound (g:=11) mass cut firstPrice old
    obtain ⟨r,_,key⟩:=physical_class 11 20
    let u₀ : ℕ := 48840217240063511075600
    have candidate := (key u₀).mp ⟨2245104153115638433607318700371,16170067620990109,
      by decide +kernel,by decide +kernel⟩
    have current := (key u).mp ⟨w,t,mass,cut.trans (by ring)⟩
    have residue := current.trans candidate.symm
    have same : u=u₀ := residue.eq_of_lt_of_lt (before_period bound) (by decide +kernel)
    rw [same] at bound
    revert bound
    decide +kernel
  exact ⟨fun h=>absent (Or.inl h),fun h=>absent (Or.inr h)⟩

/-- Any historical survivor on this phase can take at most five laps per
two tower levels plus thirteen, including phases whose child price is unknown. -/
theorem lap_ceiling {g u w L v : ℕ} (mass : physical u+3=2^(g+3)*w)
    (near : 3^(g+1)*w=35+2^26*(4^L*v)) (old : S (B u) ∨ Residual4 (B u)) :
    2*L≤5*(g+3)+26 := by
  let h:=g+3
  have jl : 2*shortLaps h≤3*h+1 := by unfold shortLaps;omega
  by_cases less : L<shortLaps h
  · dsimp only [h] at jl less;omega
  obtain ⟨q,eqn⟩:=Nat.exists_eq_add_of_le (show shortLaps h≤L by omega)
  have pos:=cofactor_positive near
  rw [eqn] at near
  have four:=surplus mass near (short_rate h) old
  have high : 2^(2*q)≤2^(29+2*(g+1)) := calc
    _ = 4^q := by rw [pow_mul];rfl
    _ ≤ 4^q*v := Nat.le_mul_of_pos_right _ pos
    _ ≤ 2^29*3^(g+1) := four
    _ ≤ 2^29*4^(g+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [pow_add (2:ℕ) 29 _,pow_mul];rfl
  have le:=(Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp high
  dsimp only [h] at jl eqn
  omega

#print axioms height_fourteen
#print axioms lap_ceiling
end CollatzConjecture.OriginalPostExitSparseExclusion
