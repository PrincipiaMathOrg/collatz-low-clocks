import Collatz.Ledger.MixedResiduesMore

/-! # The finite terminating component in the 128-clock alternative

A binary tree groups all inputs whose affine iterates already lie
below their starting values. Once a branch contains only one positive
input in the interval, a bounded ordinary trajectory supplies its drop.
-/
namespace CollatzConjecture.OriginalSmallClockTermination

open Function
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

private def next (z : ℕ) := if z%2=0 then z/2 else (3*z+1)/2
private def rise (z s : ℕ) := if z%2=0 then s else 3*s

private theorem actual (z : ℕ) : next z=T z := by
  simp only [next,shortcutStep,Nat.even_iff]

private theorem affine (z s u : ℕ) : T (z+2*(s*u))=next z+rise z s*u := by
  have eqn:=shortcutIterate_add_pow 1 z (s*u)
  simp only [iterate_one,pow_one,shortcutSlope,Nat.mul_one] at eqn
  rw [eqn,←actual]
  by_cases h : Even z
  · have t:=Nat.even_iff.mp h
    simp [h,t,rise]
  · have t : z%2≠0 := fun v=>h (Nat.even_iff.mpr v)
    simp [h,t,rise,Nat.mul_assoc]

private def drop (b : ℕ) : ℕ→ℕ→Bool
  | 0,z => decide (z<b)
  | k+1,z => if z<b then true else drop b k (next z)

private theorem drop_sound (b k z : ℕ) (yes : drop b k z=true) : ∃ j, T^[j] z<b := by
  induction k generalizing z with
  | zero => exact ⟨0,of_decide_eq_true yes⟩
  | succ k ih =>
    unfold drop at yes
    split at yes
    · exact ⟨0,by assumption⟩
    · obtain ⟨j,hit⟩:=ih _ yes
      exact ⟨j+1,by rw [iterate_succ_apply,←actual];exact hit⟩

private def finish (N fuel b a z s : ℕ) (branches : Bool) :=
  if N≤b then true else if z<b ∧ s≤a then true else
  if N≤b+a then drop b fuel z else branches

private def tree (N fuel : ℕ) : ℕ→ℕ→ℕ→ℕ→ℕ→Bool
  | 0,b,a,z,s => finish N fuel b a z s false
  | d+1,b,a,z,s => finish N fuel b a z s
      (tree N fuel d b (2*a) (next z) (rise z s) &&
       tree N fuel d (b+a) (2*a) (next (z+s)) (rise (z+s) s))

private theorem finish_sound {N fuel b a z s t : ℕ} {branches : Bool}
    (yes : finish N fuel b a z s branches=true) (inside : b+a*t<N)
    (deeper : branches=true → ∃ j, T^[j] (z+s*t)<b+a*t) :
    ∃ j, T^[j] (z+s*t)<b+a*t := by
  unfold finish at yes
  split at yes
  · omega
  · split at yes
    next cheaper => exact ⟨0,Nat.add_lt_add_of_lt_of_le cheaper.1
      (Nat.mul_le_mul_right t cheaper.2)⟩
    next =>
      split at yes
      next last =>
        have zero : t=0 := by
          by_contra! nz
          have mul:=Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero nz)
          omega
        subst t
        simpa only [Nat.mul_zero,Nat.add_zero] using (drop_sound b fuel z yes)
      next => exact deeper yes

private theorem tree_sound {N fuel : ℕ} (d b a z s t : ℕ)
    (yes : tree N fuel d b a z s=true) (inside : b+a*t<N) :
    ∃ j, T^[j] (z+s*t)<b+a*t := by
  induction d generalizing b a z s t with
  | zero => exact finish_sound yes inside (by simp)
  | succ d ih =>
    apply finish_sound yes inside
    intro pair
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp pair
    let r:=t%2
    let u:=t/2
    have form : t=r+2*u := by dsimp only [r,u];omega
    have choice : r=0 ∨ r=1 := by dsimp only [r];omega
    have sub : tree N fuel d (b+a*r) (2*a) (next (z+s*r)) (rise (z+s*r) s)=true := by
      rcases choice with h|h
      · simpa only [h,Nat.mul_zero,Nat.add_zero] using left
      · simpa only [h,Nat.mul_one] using right
    have initial : b+a*t=(b+a*r)+(2*a)*u := by rw [form];ring
    have orbit : z+s*t=(z+s*r)+2*(s*u) := by rw [form];ring
    obtain ⟨j,small⟩:=ih _ _ _ _ u sub (by rw [←initial];exact inside)
    refine ⟨j+1,?_⟩
    rw [iterate_succ_apply,orbit,affine,initial]
    exact small

private theorem checked : tree 123841 118 17 2 1 2 1=true := by decide +kernel

private theorem positive {n : ℕ} (hn : 0<n) (j : ℕ) : 0<T^[j] n := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    rw [iterate_succ_apply',shortcutStep]
    split
    next h => rw [Nat.even_iff] at h;omega
    next => omega

/-- Every positive state strictly below 123841 reaches one by ordinary
shortcut steps. The proof inducts on the starting value. -/
theorem reaches_one {n : ℕ} (pos : 0<n) (cap : n<123841) : ∃ j, T^[j] n=1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases one : n=1
    · exact ⟨0,one⟩
    have form : 2+1*(n-2)=n := by omega
    obtain ⟨j,smaller⟩:=tree_sound 17 2 1 2 1 (n-2) checked (by rw [form];exact cap)
    rw [form] at smaller
    obtain ⟨k,hit⟩:=ih _ smaller (positive pos j) (smaller.trans cap)
    exact ⟨k+j,by rw [iterate_add_apply];exact hit⟩

/-- A visit to the interval certifies termination of the starting trajectory. -/
theorem reaches_one_of_visit {n t : ℕ} (pos : 0<n) (cap : T^[t] n<123841) :
    ∃ j, T^[j] n=1 := by
  obtain ⟨k,hit⟩:=reaches_one (positive pos t) cap
  exact ⟨k+t,by rw [iterate_add_apply];exact hit⟩

#print axioms reaches_one
end CollatzConjecture.OriginalSmallClockTermination
