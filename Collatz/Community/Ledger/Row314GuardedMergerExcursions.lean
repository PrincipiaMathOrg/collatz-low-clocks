import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic

namespace CollatzConjecture.Row314GuardedMergerExcursions

open Relation

/-- For a segment below odd-count difference one, depth records its
    deficit. Swapping the two arms handles a segment above one. -/
structure State where
  depth : ℕ
  first : ℕ
  second : ℕ

inductive Step : State → State → Prop where
  | evenEven (d a b : ℕ) : Step ⟨d,2*a,2*b⟩ ⟨d,a,b⟩
  | oddOdd (d a b : ℕ) : Step ⟨d,2*a+1,2*b+1⟩ ⟨d,3*a+2,3*b+2⟩
  | oddEven (d a b : ℕ) : Step ⟨d,2*a+1,2*b⟩ ⟨d+1,3*a+2,b⟩
  | evenOdd (d a b : ℕ) : Step ⟨d+1,2*a,2*b+1⟩ ⟨d,a,3*b+2⟩

def ScaledOrder (s : State) : Prop := s.first < 3^s.depth*s.second

/-- Each transition represents the actual shortcut on both arms. -/
theorem step_shortcut {s u : State} (step : Step s u) :
    shortcutStep s.first=u.first ∧ shortcutStep s.second=u.second := by
  cases step <;> simp only [shortcutStep,Nat.even_iff] <;> constructor <;> split_ifs <;> omega

/-- Strict scaled order is preserved throughout an excursion on the
    side selected by the smaller odd arm. -/
theorem scaled_order_step {s u : State} (step : Step s u) (ordered : ScaledOrder s) :
    ScaledOrder u := by
  cases step with
  | evenEven d a b =>
    simp only [ScaledOrder,Nat.mul_left_comm _ 2] at ordered ⊢
    omega
  | oddOdd d a b =>
    have pos : 0<(3:ℕ)^d := Nat.pow_pos (by decide)
    simp only [ScaledOrder,Nat.mul_add,Nat.mul_one] at ordered ⊢
    nlinarith only [ordered,pos]
  | oddEven d a b =>
    simp only [ScaledOrder,pow_succ] at ordered ⊢
    nlinarith only [ordered]
  | evenOdd d a b =>
    have pos : 0<(3:ℕ)^d := Nat.pow_pos (by decide)
    simp only [ScaledOrder,pow_succ] at ordered ⊢
    nlinarith only [ordered,pos]

theorem scaled_order_path {s u : State} (path : ReflTransGen Step s u)
    (ordered : ScaledOrder s) : ScaledOrder u := by
  induction path with
  | refl => exact ordered
  | tail _ step ih => exact scaled_order_step step ih

/-- If the first departure from balanced odd counts uses the smaller odd
    arm, no first return on that side gives equal endpoints. -/
theorem smaller_odd_arm_cannot_merge_on_return {a b x y : ℕ} (smaller : 2*a+1<2*b)
    (rest : ReflTransGen Step ⟨1,3*a+2,b⟩ ⟨0,x,y⟩) : x<y := by
  have whole := ReflTransGen.head (Step.oddEven 0 a b) rest
  simpa only [ScaledOrder,pow_zero,one_mul] using
    scaled_order_path whole (by simpa only [ScaledOrder,pow_zero,one_mul] using smaller)

/-- Equality at a nonzero excursion depth is already a barrier to a
    merger on returning to depth zero. -/
def ReturnBarrier (s : State) : Prop :=
  ScaledOrder s ∨ (0<s.depth ∧ s.first=3^s.depth*s.second)

theorem barrier_step {s u : State} (step : Step s u) (bad : ReturnBarrier s) :
    ReturnBarrier u := by
  rcases bad with order|⟨depth,equal⟩
  · exact .inl (scaled_order_step step order)
  cases step with
  | evenEven d a b =>
    exact .inr ⟨depth,by
      change 2*a=(3:ℕ)^d*(2*b) at equal
      change a=(3:ℕ)^d*b
      nlinarith only [equal]⟩
  | oddOdd d a b =>
    apply Or.inl
    have large : 1<(3:ℕ)^d := by
      change 0<d at depth
      simpa only [pow_zero] using Nat.pow_lt_pow_right (by decide : 1<(3:ℕ)) depth
    change 2*a+1=(3:ℕ)^d*(2*b+1) at equal
    change 3*a+2<(3:ℕ)^d*(3*b+2)
    nlinarith only [equal,large]
  | oddEven d a b =>
    exfalso
    change 2*a+1=(3:ℕ)^d*(2*b) at equal
    rw [Nat.mul_left_comm _ 2] at equal
    omega
  | evenOdd d a b =>
    exfalso
    change 2*a=(3:ℕ)^(d+1)*(2*b+1) at equal
    have powOdd : Odd ((3:ℕ)^(d+1)) := (show Odd (3:ℕ) by decide).pow
    have rhsOdd : Odd ((3:ℕ)^(d+1)*(2*b+1)) := powOdd.mul ⟨b,by ring⟩
    obtain ⟨q,parity⟩ := rhsOdd
    rw [parity] at equal
    omega

theorem barrier_path {s u : State} (path : ReflTransGen Step s u) (bad : ReturnBarrier s) :
    ReturnBarrier u := by
  induction path with
  | refl => exact bad
  | tail _ step ih => exact barrier_step step ih

/-- An excursion ending in a direct merger stays strictly on the active
    side of the scaled order at every positive-depth state. -/
theorem active_of_merging_return {d a b x : ℕ} (depth : 0<d)
    (path : ReflTransGen Step ⟨d,a,b⟩ ⟨0,x,x⟩) : 3^d*b<a := by
  by_contra h
  have limit : a≤3^d*b := Nat.le_of_not_gt h
  have bad : ReturnBarrier ⟨d,a,b⟩ := by
    rcases lt_or_eq_of_le limit with lt|eq
    · exact .inl lt
    · exact .inr ⟨depth,eq⟩
  have stopped := barrier_path path bad
  simp [ReturnBarrier,ScaledOrder] at stopped

#print axioms active_of_merging_return

#print axioms step_shortcut
#print axioms scaled_order_path
#print axioms smaller_odd_arm_cannot_merge_on_return
end CollatzConjecture.Row314GuardedMergerExcursions
