import Mathlib

/-!
# Staircase completeness: invariant transfer iff reachability

Abstract core for lean-825c26748d1a (note n-009eb5a938).  `StairAdj` is any adjacency
relation on labels, `E` a label invariant preserved by every adjacency step.  A predicate `P`
is `Invariant` if it propagates along adjacency steps.

* `transfer_of_reflTransGen` : invariant predicates transfer along `ReflTransGen StairAdj`;
* `E_eq_of_reflTransGen` : `E` is constant along such paths;
* `transfer_all_invariant_iff` : `(∀ P, Invariant P → P u → P v) ↔ ReflTransGen StairAdj u v`;
* `transfer_all_invariant_E_iff` : the same with `P` restricted to `E`-preserving invariants
  (predicates supported on the `E`-level of `u`);
* `transfer_both_ways_iff_of_symm` : for symmetric adjacency, two-way transfer for every
  invariant `P` iff reachability.

The identification of `StairAdj` and `E` with the actual one-family staircase labels is not
part of this file.
-/

namespace CollatzConjecture.StaircaseCompleteness

open Relation

variable {α β : Type*} (StairAdj : α → α → Prop)

/-- `P` propagates along every adjacency step. -/
def Invariant (P : α → Prop) : Prop := ∀ a b, StairAdj a b → P a → P b

/-- `E` is preserved by every adjacency step. -/
def Preserves (E : α → β) : Prop := ∀ a b, StairAdj a b → E a = E b

variable {StairAdj}

theorem transfer_of_reflTransGen {P : α → Prop} (hP : Invariant StairAdj P) {u v : α}
    (h : ReflTransGen StairAdj u v) (hu : P u) : P v := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih => exact hP _ _ hbc ih

theorem E_eq_of_reflTransGen {E : α → β} (hE : Preserves StairAdj E) {u v : α}
    (h : ReflTransGen StairAdj u v) : E u = E v :=
  transfer_of_reflTransGen (P := fun a => E u = E a)
    (fun a b hab ha => ha.trans (hE a b hab)) h rfl

theorem invariant_reachable (u : α) : Invariant StairAdj (fun a => ReflTransGen StairAdj u a) :=
  fun _ _ hab h => h.tail hab

theorem transfer_all_invariant_iff (u v : α) :
    (∀ P : α → Prop, Invariant StairAdj P → P u → P v) ↔ ReflTransGen StairAdj u v :=
  ⟨fun h => h _ (invariant_reachable u) ReflTransGen.refl,
   fun h _ hP hu => transfer_of_reflTransGen hP h hu⟩

/-- Completeness restricted to `E`-preserving invariants: predicates that hold only on the
`E`-level of `u`.  The reachable set is such a predicate. -/
theorem transfer_all_invariant_E_iff {E : α → β} (hE : Preserves StairAdj E) (u v : α) :
    (∀ P : α → Prop, Invariant StairAdj P → (∀ a, P a → E a = E u) → P u → P v) ↔
      ReflTransGen StairAdj u v := by
  constructor
  · intro h
    exact h _ (invariant_reachable u) (fun a ha => (E_eq_of_reflTransGen hE ha).symm)
      ReflTransGen.refl
  · intro h P hP _ hu
    exact transfer_of_reflTransGen hP h hu

/-- Consumer form: along a path, every invariant transfers and `E` is equal. -/
theorem transfer_and_E_eq_of_reflTransGen {E : α → β} (hE : Preserves StairAdj E) {u v : α}
    (h : ReflTransGen StairAdj u v) :
    (∀ P : α → Prop, Invariant StairAdj P → P u → P v) ∧ E u = E v :=
  ⟨fun _ hP hu => transfer_of_reflTransGen hP h hu, E_eq_of_reflTransGen hE h⟩

/-- For symmetric adjacency: two-way transfer of every invariant iff reachability. -/
theorem transfer_both_ways_iff_of_symm (hsymm : ∀ a b, StairAdj a b → StairAdj b a) (u v : α) :
    (∀ P : α → Prop, Invariant StairAdj P → (P u ↔ P v)) ↔ ReflTransGen StairAdj u v := by
  constructor
  · intro h
    exact (h _ (invariant_reachable u)).1 ReflTransGen.refl
  · intro h P hP
    have h' : ReflTransGen StairAdj v u := by
      induction h with
      | refl => exact ReflTransGen.refl
      | tail _ hbc ih => exact ReflTransGen.head (hsymm _ _ hbc) ih
    exact ⟨transfer_of_reflTransGen hP h, transfer_of_reflTransGen hP h'⟩

end CollatzConjecture.StaircaseCompleteness
