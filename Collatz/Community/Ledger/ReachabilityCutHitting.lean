import Mathlib.Tactic.Ring

/-!
Reachability cut-hitting equivalence (lean-9a043cdf93ea),
specified by tcejvan19: feasible shared additions iff hitting
every candidate cut, under finite graph reachability hypotheses.

Abstract graph layer only.  `E` is the base directed edge
relation, `A` the candidate additions, and `S ⊆ A` the selected
shared additions.  `S` is feasible when the target is reachable
from the source using base edges together with `S`.  A cut is a
vertex set containing the source, excluding the target, and
crossed by no base edge; its candidate cut is the set of
candidate edges leaving it.

Main theorem: `S` is feasible iff `S` meets every candidate
cut.  Finiteness is not needed for this equivalence, so the
theorem is stated for arbitrary vertex type and candidate set;
in particular it applies under the delegated finite hypotheses.
Also proved: monotonicity in the selected set, the empty
selection criterion, and a concrete example showing that
hitting one named cut is not sufficient -- every cut must be
hit.

Scope: no concrete buyer, helper pool, price, or callback is
instantiated here; neither callback is discharged.
-/

namespace CollatzConjecture
namespace ReachabilityCutHitting

/-- Reachability by zero or more directed edges. -/
inductive Reach {α : Type*} (E : α → α → Prop) : α → α → Prop
  | refl (a : α) : Reach E a a
  | step {a b c : α} : Reach E a b → E b c → Reach E a c

/-- Edges available after selecting shared additions `S`. -/
def WithSelected {α : Type*} (E : α → α → Prop)
    (S : Set (α × α)) : α → α → Prop :=
  fun a b => E a b ∨ (a, b) ∈ S

/-- A selection is feasible when it makes the target reachable. -/
def Feasible {α : Type*} (E : α → α → Prop) (s t : α)
    (S : Set (α × α)) : Prop :=
  Reach (WithSelected E S) s t

/-- A base-edge cut separating source from target. -/
def IsCut {α : Type*} (E : α → α → Prop) (s t : α)
    (X : Set α) : Prop :=
  s ∈ X ∧ t ∉ X ∧ ∀ a ∈ X, ∀ b ∉ X, ¬ E a b

/-- Candidate edges leaving a vertex set. -/
def Crossing {α : Type*} (A : Set (α × α)) (X : Set α) :
    Set (α × α) :=
  {e ∈ A | e.1 ∈ X ∧ e.2 ∉ X}

/-- A candidate cut: the crossing candidate edges of a cut. -/
def IsCandidateCut {α : Type*} (E : α → α → Prop) (s t : α)
    (A : Set (α × α)) (C : Set (α × α)) : Prop :=
  ∃ X, IsCut E s t X ∧ C = Crossing A X

/-- The selection hits every candidate cut. -/
def HitsAllCuts {α : Type*} (E : α → α → Prop) (s t : α)
    (A S : Set (α × α)) : Prop :=
  ∀ X, IsCut E s t X →
    ∃ e, e ∈ S ∧ e ∈ Crossing A X

/-- A feasible path must leave every cut through a selected
candidate edge. -/
theorem exists_selected_crossing_of_feasible
    {α : Type*} {E : α → α → Prop} {s t : α}
    {A S : Set (α × α)} (hS : S ⊆ A)
    (hfeas : Feasible E s t S)
    {X : Set α} (hcut : IsCut E s t X) :
    ∃ e, e ∈ S ∧ e ∈ Crossing A X := by
  -- Generalize the endpoint: any reachable vertex outside `X`
  -- is reached by a path whose first exit uses a selected edge.
  have key : ∀ {a : α}, Reach (WithSelected E S) s a →
      a ∉ X → ∃ e, e ∈ S ∧ e ∈ Crossing A X := by
    intro a hreach
    induction hreach with
    | refl =>
        intro ha
        exact absurd hcut.1 ha
    | step hab hbc ih =>
        rename_i b c
        intro hc
        by_cases hb : b ∈ X
        · rcases hbc with hbase | hsel
          · exact absurd hbase (hcut.2.2 b hb c hc)
          · exact ⟨(b, c), hsel, hS hsel, hb, hc⟩
        · exact ih hb
  exact key hfeas hcut.2.1

/-- Main equivalence: feasible shared additions are exactly the
selections hitting every candidate cut.  No finiteness
hypothesis is needed. -/
theorem feasible_iff_hitsAllCuts
    {α : Type*} {E : α → α → Prop} {s t : α}
    {A S : Set (α × α)} (hS : S ⊆ A) :
    Feasible E s t S ↔ HitsAllCuts E s t A S := by
  constructor
  · intro hfeas X hcut
    exact exists_selected_crossing_of_feasible hS hfeas hcut
  · intro hhits
    by_contra hnot
    -- The reachable set itself is a cut that `S` cannot hit.
    let X : Set α := {a | Reach (WithSelected E S) s a}
    have hcut : IsCut E s t X := by
      refine ⟨Reach.refl s, hnot, ?_⟩
      intro a ha b hb hbase
      exact hb (Reach.step ha (Or.inl hbase))
    obtain ⟨e, heS, _heA, he1, he2⟩ := hhits X hcut
    exact he2 (Reach.step he1 (Or.inr heS))

/-- The same equivalence phrased over candidate-cut sets. -/
theorem feasible_iff_hits_candidate_cuts
    {α : Type*} {E : α → α → Prop} {s t : α}
    {A S : Set (α × α)} (hS : S ⊆ A) :
    Feasible E s t S ↔
      ∀ C, IsCandidateCut E s t A C → ∃ e, e ∈ S ∧ e ∈ C := by
  rw [feasible_iff_hitsAllCuts hS]
  constructor
  · intro h C ⟨X, hcut, hC⟩
    subst hC
    exact h X hcut
  · intro h X hcut
    exact h (Crossing A X) ⟨X, hcut, rfl⟩

/-- Reachability is monotone in the edge relation. -/
theorem reach_mono {α : Type*} {E F : α → α → Prop}
    (hEF : ∀ a b, E a b → F a b) {s t : α}
    (h : Reach E s t) : Reach F s t := by
  induction h with
  | refl => exact Reach.refl _
  | step _ hbc ih => exact Reach.step ih (hEF _ _ hbc)

/-- Feasibility is monotone in the selected additions. -/
theorem feasible_mono {α : Type*} {E : α → α → Prop} {s t : α}
    {S S' : Set (α × α)} (hSS' : S ⊆ S')
    (h : Feasible E s t S) : Feasible E s t S' := by
  apply reach_mono _ h
  intro a b hab
  rcases hab with hbase | hsel
  · exact Or.inl hbase
  · exact Or.inr (hSS' hsel)

/-- Hitting every cut is monotone in the selected additions. -/
theorem hitsAllCuts_mono {α : Type*} {E : α → α → Prop}
    {s t : α} {A S S' : Set (α × α)} (hSS' : S ⊆ S')
    (h : HitsAllCuts E s t A S) : HitsAllCuts E s t A S' := by
  intro X hcut
  obtain ⟨e, heS, heC⟩ := h X hcut
  exact ⟨e, hSS' heS, heC⟩

/-- The empty selection is feasible iff the base graph already
reaches the target. -/
theorem feasible_empty_iff {α : Type*} {E : α → α → Prop}
    {s t : α} :
    Feasible E s t (∅ : Set (α × α)) ↔ Reach E s t := by
  constructor
  · intro h
    apply reach_mono _ h
    intro a b hab
    rcases hab with hbase | hsel
    · exact hbase
    · simp at hsel
  · intro h
    apply reach_mono _ h
    intro a b hbase
    exact Or.inl hbase

/-- If some cut has no crossing candidate edge at all, no
selection from the candidates is feasible. -/
theorem not_feasible_of_empty_crossing
    {α : Type*} {E : α → α → Prop} {s t : α}
    {A S : Set (α × α)} (hS : S ⊆ A)
    {X : Set α} (hcut : IsCut E s t X)
    (hempty : Crossing A X = ∅) :
    ¬ Feasible E s t S := by
  intro hfeas
  obtain ⟨e, _heS, heC⟩ :=
    exists_selected_crossing_of_feasible hS hfeas hcut
  rw [hempty] at heC
  simp at heC

/-- Hitting one named cut is not sufficient.  With no base
edges, candidates `0→1`, `0→2`, `1→3`, the selection `{0→2}`
hits the cut `{0}` but does not reach `3`; it misses the cut
`{0, 2}`, whose only crossing candidate is `0→1`. -/
theorem one_cut_not_sufficient :
    let E : Nat → Nat → Prop := fun _ _ => False
    let A : Set (Nat × Nat) := {(0, 1), (0, 2), (1, 3)}
    let S : Set (Nat × Nat) := {(0, 2)}
    IsCut E 0 3 {0} ∧
      (∃ e, e ∈ S ∧ e ∈ Crossing A {0}) ∧
      ¬ Feasible E 0 3 S := by
  refine ⟨⟨rfl, by decide, fun a _ b _ h => h⟩,
    ⟨(0, 2), rfl, by decide, rfl, by decide⟩, ?_⟩
  intro hreach
  -- Every vertex reachable with `S = {(0, 2)}` is `0` or `2`.
  have key : ∀ {a : Nat},
      Reach (WithSelected (fun _ _ => False) {(0, 2)}) 0 a →
      a = 0 ∨ a = 2 := by
    intro a h
    induction h with
    | refl => exact Or.inl rfl
    | step _ hbc _ih =>
        rcases hbc with hbase | hsel
        · exact hbase.elim
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hsel
          obtain ⟨-, rfl⟩ := hsel
          exact Or.inr rfl
  rcases key hreach with h | h <;> omega

end ReachabilityCutHitting
end CollatzConjecture
