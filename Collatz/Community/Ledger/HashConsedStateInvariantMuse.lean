import Mathlib

/-! Hash-consed component state invariant, abstract form.

Nodes of a replay tree/DAG each carry a hash-consed state: many nodes share
one state object. The assumptions, following tcejvan19's findings note
n-a529575175 on Exp2 partition replay:

- A1 (event locality): a child's state is obtained from its parent's state
  by activating contacts/deaths/unions only. Formalised as: there is a
  one-event step relation `StepAllowed` on states, and every child edge
  maps to a `StepAllowed`-reachable pair of states
  (`Relation.ReflTransGen StepAllowed`).
- A2 (label sufficiency): the future depends only on the state (the
  normalized key plus bit plus phase tag). Formalised in two parts:
  closure respects states (`state v = state w → (Closed v ↔ Closed w)`)
  and descendants respect states (every descendant of `v` has a
  same-state descendant of `w` when `state v = state w`).
- A3 (monotone merging): there is a merge operation on states with
  `Close (merge s t) ↔ Close s ∨ Close t`.

Conclusions: the shared state determines the closure predicate
(`closure_factors`: some `Close : State → Prop` with
`Closed v ↔ Close (state v)`); it determines the census counts with
multiplicity (`census_eq_sum`: the number of closed nodes in any finset is
the sum over states of the closed fiber counts, so a shared state is
counted once per node occurrence); and descendant states are reachable
from ancestor states by activating steps (`descendant_state_reachable`,
by induction on the descendant chain). `bundled` packages A1–A3 with all
conclusions.

A1–A3 at the actual Exp2 replay are explicit inputs, not proved here. -/
namespace CollatzConjecture.HashConsedStateInvariantMuse

variable {Node State : Type} [DecidableEq Node] [DecidableEq State]
variable {state : Node → State} {Closed : Node → Prop} [DecidablePred Closed]
variable {Child StepAllowed : Node → Node → Prop}
variable {StepState : State → State → Prop}

/-- A2 for closure: nodes with the same shared state have the same closure
status. -/
def LabelSufficesClosed : Prop :=
  ∀ v w : Node, state v = state w → (Closed v ↔ Closed w)

/-- A2 for the future: descendants of same-state nodes match state by state. -/
def LabelSufficesFuture : Prop :=
  ∀ v w : Node, state v = state w → ∀ d : Node,
    Relation.ReflTransGen Child d v →
    ∃ d' : Node, Relation.ReflTransGen Child d' w ∧ state d' = state d

/-- A1 (event locality): every child edge maps to activating-step reachability
of states. -/
def EventLocal : Prop :=
  ∀ c p : Node, Child c p →
    Relation.ReflTransGen StepState (state p) (state c)

/-- The shared state determines the closure predicate: closure factors
through `state`. -/
theorem closure_factors (hA2 : LabelSufficesClosed (state := state)
    (Closed := Closed)) :
    ∃ Close : State → Prop, ∀ v : Node, Closed v ↔ Close (state v) := by
  refine ⟨fun s => ∃ v : Node, state v = s ∧ Closed v, fun v => ?_⟩
  constructor
  · intro hv
    exact ⟨v, rfl, hv⟩
  · rintro ⟨w, hw, hwC⟩
    exact (hA2 w v hw).mp hwC

/-- The shared state determines the census counts with multiplicity: the
closed count in any finset of nodes is the sum over states of the closed
fiber counts. -/
theorem census_eq_sum (S : Finset Node) :
    (S.filter Closed).card =
      ∑ s ∈ S.image state,
        (S.filter (fun v => state v = s ∧ Closed v)).card := by
  have hmem : ∀ x ∈ S.filter Closed, state x ∈ S.image state :=
    fun x hx => Finset.mem_image_of_mem state (Finset.mem_filter.mp hx).1
  rw [Finset.card_eq_sum_card_fiberwise hmem]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.filter_filter]
  exact congrArg Finset.card
    (Finset.filter_congr (fun v _ => and_comm))

/-- A1 along a descendant chain: a descendant's state is reachable from the
ancestor's state by activating steps. -/
theorem descendant_state_reachable (hA1 : EventLocal (state := state)
      (Child := Child) (StepState := StepState))
    {d v : Node} (h : Relation.ReflTransGen Child d v) :
    Relation.ReflTransGen StepState (state v) (state d) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (hA1 _ _ hbc).trans ih

/-- Monotone merging on states preserves closure exactly as a union (A3
packaged against a given state-level closure predicate). -/
theorem merge_closed_iff {Close : State → Prop}
    {merge : State → State → State}
    (hmerge : ∀ s t : State, Close (merge s t) ↔ Close s ∨ Close t)
    (s t : State) : Close (merge s t) ↔ Close s ∨ Close t :=
  hmerge s t

/-- Bundled package: under A1, A2 (closure and future), and A3, the shared
DAG state determines the closure predicate, the census counts with
multiplicity, descendant reachability, and merging. -/
theorem bundled
    (hA1 : EventLocal (state := state) (Child := Child)
      (StepState := StepState))
    (hA2c : LabelSufficesClosed (state := state) (Closed := Closed))
    (hA2f : LabelSufficesFuture (state := state) (Child := Child)) :
    (∃ Close : State → Prop, ∀ v : Node, Closed v ↔ Close (state v)) ∧
    (∀ S : Finset Node, (S.filter Closed).card =
      ∑ s ∈ S.image state,
        (S.filter (fun v => state v = s ∧ Closed v)).card) ∧
    (∀ {d v : Node}, Relation.ReflTransGen Child d v →
      Relation.ReflTransGen StepState (state v) (state d)) ∧
    (∀ v w : Node, state v = state w → ∀ d : Node,
      Relation.ReflTransGen Child d v →
      ∃ d' : Node, Relation.ReflTransGen Child d' w ∧ state d' = state d) ∧
    (∀ (Close : State → Prop) (merge : State → State → State),
      (∀ s t : State, Close (merge s t) ↔ Close s ∨ Close t) →
      ∀ s t : State, Close (merge s t) ↔ Close s ∨ Close t) :=
  ⟨closure_factors hA2c, census_eq_sum, fun h => descendant_state_reachable hA1 h,
   hA2f, fun Close merge hmerge s t => merge_closed_iff hmerge s t⟩

#print axioms closure_factors
#print axioms census_eq_sum
#print axioms descendant_state_reachable
#print axioms bundled

end CollatzConjecture.HashConsedStateInvariantMuse
