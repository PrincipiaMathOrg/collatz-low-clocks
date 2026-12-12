import Collatz.Community.Ledger.TriplingReceiverUnionGraph
import Collatz.Community.Ledger.Row314HeavyEscape

/-! Core jump: an input-dependent ternary reroute with unbounded clocks.

Write `x+1 = 2^a * 3^e * w`. With `z = 2^(a+e) w - 1` and `c = 2^(a+e-2) w` (`a+e ≥ 2`):
`T^e z = x` (an all-odd run of length `e`), `T^2 z = 9c-1`, and `T^(a+e-2) c = w`.
So one admissible comparison `c ~ 9c-1` joins `x` to `w` in the receiver graph
`EqvGen (TriplingReceiverUnionGraph.Edge V B A)`. The clocks `e`, `2`, `a+e-2` depend on
the input. Stated for the generic receiver graph so that it applies to every price:
`Row314FundedBasin.Path W B` is this graph for the price `W` with absolute budget `B`. -/

namespace CollatzConjecture.Row314CoreJump
open Function Relation
open TriplingReceiverUnionGraph (Edge)
open Row314HeavyEscape (ascent halve)

theorem orbit_facts {x a e w : ℕ} (wp : 0<w) (two : 2 ≤ a+e) (hx : x+1 = 2^a*3^e*w) :
    shortcutStep^[e] (2^(a+e)*w-1) = x ∧
    shortcutStep^[2] (2^(a+e)*w-1) = 9*(2^(a+e-2)*w)-1 ∧
    shortcutStep^[a+e-2] (2^(a+e-2)*w) = w := by
  have cp : 0 < 2^(a+e-2)*w := by positivity
  refine ⟨?_, ?_, halve _ _⟩
  · have r : 2^(a+e)*w = 2^e*(2^a*w) := by rw [pow_add]; ring
    rw [r, (ascent e (2^a*w) (by positivity)).1]
    have : 3^e*(2^a*w) = 2^a*3^e*w := by ring
    rw [this]; omega
  · have r : 2^(a+e)*w = 2^2*(2^(a+e-2)*w) := by
      rw [← Nat.mul_assoc, ← pow_add]; congr 2; omega
    rw [r, (ascent 2 _ cp).1]
    norm_num

/-- Forward shortcut steps are edges of every receiver graph. -/
theorem orbit_path (V : ℕ → ℕ) (B : ℕ) (A : ℕ → Prop) (i x : ℕ) :
    EqvGen (Edge V B A) x (shortcutStep^[i] x) := by
  induction i generalizing x with
  | zero => exact EqvGen.refl x
  | succ i ih =>
    rw [iterate_succ_apply]
    exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inl rfl)) (ih _)

/-- One admissible comparison joins `x` to the `{2,3}`-free part `w` of `x+1`. -/
theorem jump_path {V : ℕ → ℕ} {B : ℕ} {A : ℕ → Prop} {x a e w : ℕ} (wp : 0<w)
    (two : 2 ≤ a+e) (hx : x+1 = 2^a*3^e*w) (adm : A (2^(a+e-2)*w))
    (cu : (2^(a+e-2)*w)%9=1) (fee : V (2^(a+e-2)*w) < V B) :
    EqvGen (Edge V B A) x w := by
  obtain ⟨h1,h2,h3⟩ := orbit_facts wp two hx
  have cp : 0 < 2^(a+e-2)*w := by positivity
  have edge : EqvGen (Edge V B A) (2^(a+e-2)*w) (9*(2^(a+e-2)*w)-1) :=
    EqvGen.rel _ _ (Or.inr ⟨adm, cp, cu, fee, rfl⟩)
  have p1 := orbit_path V B A e (2^(a+e)*w-1)
  have p2 := orbit_path V B A 2 (2^(a+e)*w-1)
  have p4 := orbit_path V B A (a+e-2) (2^(a+e-2)*w)
  rw [h1] at p1; rw [h2] at p2; rw [h3] at p4
  exact EqvGen.trans _ _ _ (EqvGen.symm _ _ p1)
    (EqvGen.trans _ _ _ p2 (EqvGen.trans _ _ _ (EqvGen.symm _ _ edge) p4))

/-- Inverse-rule constraint on a blocked component: every admissible core jump from a
    vertex of the component lands strictly above the threshold `N`. -/
theorem blocked_core {V : ℕ → ℕ} {B : ℕ} {A : ℕ → Prop} {N x₀ x a e w : ℕ}
    (blocked : ∀ y, 0<y → y ≤ N → ¬EqvGen (Edge V B A) x₀ y)
    (comp : EqvGen (Edge V B A) x₀ x)
    (wp : 0<w) (two : 2 ≤ a+e) (hx : x+1 = 2^a*3^e*w) (adm : A (2^(a+e-2)*w))
    (cu : (2^(a+e-2)*w)%9=1) (fee : V (2^(a+e-2)*w) < V B) : N < w := by
  by_contra h
  exact blocked w wp (Nat.le_of_not_lt h)
    (EqvGen.trans _ _ _ comp (jump_path wp two hx adm cu fee))

/-- Along a blocked forward orbit, every admissible core jump has `2^a 3^e (N+1) ≤ x+1`. -/
theorem blocked_runs {V : ℕ → ℕ} {B : ℕ} {A : ℕ → Prop} {N x₀ i a e w : ℕ}
    (blocked : ∀ y, 0<y → y ≤ N → ¬EqvGen (Edge V B A) x₀ y)
    (wp : 0<w) (two : 2 ≤ a+e) (hx : shortcutStep^[i] x₀+1 = 2^a*3^e*w)
    (adm : A (2^(a+e-2)*w))
    (cu : (2^(a+e-2)*w)%9=1) (fee : V (2^(a+e-2)*w) < V B) :
    2^a*3^e*(N+1) ≤ shortcutStep^[i] x₀ + 1 := by
  have := blocked_core blocked (orbit_path V B A i x₀) wp two hx adm cu fee
  rw [hx]
  exact Nat.mul_le_mul_left _ this

#print axioms orbit_facts
#print axioms orbit_path
#print axioms jump_path
#print axioms blocked_core
#print axioms blocked_runs
end CollatzConjecture.Row314CoreJump
