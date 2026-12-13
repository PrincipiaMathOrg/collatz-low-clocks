import Mathlib

/-!
Hereditary pruning soundness with well-founded rank; merge/fixed-point
counterexample (lean-e7792211802a).

(1) Conditional pruning wrapper: if certification of a node `v`
implies every leaf class under `v` is eliminated (heredity), then
pruning any finset of certified nodes eliminates all leaves under it.
The `heredity` hypothesis is where all side conditions live
(descendant-buyer price bound, congruence, never-Raised,
label-independence across merge edges); instantiating it for concrete
Row314FloorTable tickets is the remaining content and is not proved
here.

(2) Closure soundness by rank induction: if every certificate
dependency edge strictly decreases a rank `ρ : Node → ℕ`, then any
predicate closed under the dependency rule holds at every node.

(3) Sanity counterexample: on the 2-node merge cycle each node
depends on the other; the constant-`True` predicate is closed under
the rule (a greatest fixed point), yet no node is justified in the
inductive (least-fixed-point) sense, and no strictly decreasing rank
exists. Edge-closure alone, without heredity and rank, proves no
soundness. This discharges neither row-314 callback.
-/

namespace CollatzConjecture.HereditaryPruningSoundness

open Finset

/-- (1) Pruning wrapper: under full heredity, pruning any finset `P`
of certified nodes eliminates every leaf class under `P`. -/
theorem pruning_sound {Node Leaf : Type*} (under : Node → Finset Leaf)
    (cert : Node → Prop) (Elim : Leaf → Prop)
    (heredity : ∀ v, cert v → ∀ l ∈ under v, Elim l)
    (P : Finset Node) (hP : ∀ v ∈ P, cert v) :
    ∀ v ∈ P, ∀ l ∈ under v, Elim l :=
  fun v hv l hl => heredity v (hP v hv) l hl

/-- (2) Closure soundness by induction on a strictly decreasing
rank: any predicate closed under the dependency rule holds
everywhere. -/
theorem closure_sound_of_rank {Node : Type*} (dep : Node → Finset Node)
    (ρ : Node → ℕ) (hdec : ∀ v u, u ∈ dep v → ρ u < ρ v)
    (P : Node → Prop) (hrule : ∀ v, (∀ u ∈ dep v, P u) → P v) :
    ∀ v, P v := by
  have key : ∀ n v, ρ v ≤ n → P v := by
    intro n
    induction n with
    | zero =>
      intro v hv
      apply hrule
      intro u hu
      have hlt : ρ u < ρ v := hdec v u hu
      have hcontra : False := by omega
      exact hcontra.elim
    | succ n ih =>
      intro v hv
      apply hrule
      intro u hu
      have hlt : ρ u < ρ v := hdec v u hu
      exact ih u (by omega)
  intro v
  exact key (ρ v) v le_rfl

/-- Dependencies of the 2-node merge cycle on `Bool`: each node
depends on the other. -/
def cycleDep (v : Bool) : Finset Bool := {!v}

/-- Inductive (least-fixed-point) justification for the cycle rule:
`v` is justified when its dependency `!v` is justified. There is no
base case. -/
inductive CycleJustified : Bool → Prop
  | step : ∀ v, CycleJustified (!v) → CycleJustified v

/-- No node of the 2-node cycle is justified. -/
theorem cycle_not_justified (v : Bool) (h : CycleJustified v) : False := by
  induction h with
  | step v _ ih => exact ih

/-- The cycle admits no strictly decreasing rank: the rank
hypothesis in `closure_sound_of_rank` cannot be met here. -/
theorem cycle_has_no_rank (ρ : Bool → ℕ) :
    ¬ ∀ v u, u ∈ cycleDep v → ρ u < ρ v := by
  intro hdec
  have h1 : ρ true < ρ false := hdec false true (by simp [cycleDep])
  have h2 : ρ false < ρ true := hdec true false (by simp [cycleDep])
  omega

/-- (3) Greatest-fixed-point unsoundness: the constant-`True`
predicate is closed under the cycle rule and holds at every node,
while no node is justified. Coinductive pruning would therefore
accept both nodes of the cycle without any justification. -/
theorem cycle_greatest_fixed_point_unsound :
    ∃ P : Bool → Prop,
      (∀ v, (∀ u ∈ cycleDep v, P u) → P v) ∧
      (∀ v, P v) ∧ (∀ v, ¬ CycleJustified v) :=
  ⟨fun _ => True, fun _ _ => trivial, fun _ => trivial,
    fun v h => cycle_not_justified v h⟩

#print axioms pruning_sound
#print axioms closure_sound_of_rank
#print axioms cycle_not_justified
#print axioms cycle_has_no_rank
#print axioms cycle_greatest_fixed_point_unsound

end CollatzConjecture.HereditaryPruningSoundness
