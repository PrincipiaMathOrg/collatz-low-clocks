import Mathlib

/-!
# Single-edge component closure

Part `lean-ed7c15fab836`: one helper covers a parent iff its port
labels lie in opposite arm components.

Abstract interface: vertices `α` with an adjacency relation `adj`;
components are reachability classes under `Relation.ReflTransGen adj`.
A parent has two arms represented by vertices `armL armR` in distinct
components.  A helper with ports `p q` covers the parent iff `p` and
`q` lie in opposite arm components (in either order).  We prove the
equivalence by definition, soundness (a covering helper joins the arms
once its edge is added), and the obstruction (ports already in one
component cannot cover a parent whose arms are in distinct
components).

Interface only: no concrete Collatz graph is analysed, and neither
`noDivergentOrbit` nor `noNontrivialCycle` is discharged.
-/

namespace SingleEdgeComponentClosureW8

variable {α : Type*} (adj : α → α → Prop)

/-- Reachability in the existing graph: same component. -/
def Reach (x y : α) : Prop := Relation.ReflTransGen adj x y

/-- A helper with ports `p q` covers the parent with arms
`armL armR` iff the ports lie in opposite arm components. -/
def Covers (armL armR p q : α) : Prop :=
  (Reach adj p armL ∧ Reach adj q armR) ∨
  (Reach adj p armR ∧ Reach adj q armL)

/-- The covering equivalence, unfolded. -/
theorem covers_iff_opposite_components (armL armR p q : α) :
    Covers adj armL armR p q ↔
      (Reach adj p armL ∧ Reach adj q armR) ∨
      (Reach adj p armR ∧ Reach adj q armL) :=
  Iff.rfl

/-- Adjacency after adding the single helper edge `p — q`. -/
def adjWith (p q : α) : α → α → Prop :=
  fun x y => adj x y ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = p)

theorem reach_mono_adjWith {p q x y : α} (h : Reach adj x y) :
    Reach (adjWith adj p q) x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih (Or.inl hstep)

/-- Symmetry of reachability when adjacency is symmetric, discharging
the `hsymm` hypothesis above in the usual undirected setting. -/
theorem reach_symm_of_adj_symm (hadj : ∀ x y : α, adj x y → adj y x)
    {x y : α} (h : Reach adj x y) : Reach adj y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact (Relation.ReflTransGen.single (hadj _ _ hstep)).trans ih


/-- Soundness: a covering helper joins the two arms in the graph with
its edge added. -/
theorem covers_joins_arms {armL armR p q : α}
    (hadj : ∀ x y : α, adj x y → adj y x)
    (h : Covers adj armL armR p q) :
    Reach (adjWith adj p q) armL armR := by
  have hedge : Reach (adjWith adj p q) p q :=
    Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hedge' : Reach (adjWith adj p q) q p :=
    Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hsymm : ∀ x y : α, Reach (adjWith adj p q) x y →
      Reach (adjWith adj p q) y x := by
    apply reach_symm_of_adj_symm
    intro x y hxy
    rcases hxy with hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (hadj x y hxy)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact ((hsymm _ _ (reach_mono_adjWith adj hp)).trans hedge).trans
      (reach_mono_adjWith adj hq)
  · exact ((hsymm _ _ (reach_mono_adjWith adj hq)).trans hedge').trans
      (reach_mono_adjWith adj hp)

/-- Obstruction: if the ports already lie in one component and the
arms lie in distinct components, the helper does not cover.  Here
distinctness is the explicit hypothesis that `armL` does not reach
`armR`, and reachability is assumed symmetric on the relevant pairs
via `hsymm` (true when `adj` is symmetric). -/
theorem not_covers_of_ports_same_component {armL armR p q : α}
    (hsymm : ∀ x y : α, Reach adj x y → Reach adj y x)
    (hports : Reach adj p q)
    (harms : ¬ Reach adj armL armR) :
    ¬ Covers adj armL armR p q := by
  rintro (⟨hp, hq⟩ | ⟨hp, hq⟩)
  · exact harms (((hsymm p armL hp).trans hports).trans hq)
  · exact harms (((hsymm q armL hq).trans (hsymm p q hports)).trans hp)

end SingleEdgeComponentClosureW8
