import Mathlib

namespace CollatzConjecture.BlockerHitting

/-- Conditional core for the blocker-hitting formulation.
Blockers, feasibility and the ray-29 Q chain are not defined in the
part/thread, so they are explicit inputs. Proved exactly: a set S is
feasible (defined here as meeting every blocker) iff it hits every
blocker; hitting is monotone in S; and if some blocker is disjoint
from S then S is not feasible. -/
def Feasible {α : Type*} (blockers : Set (Set α)) (S : Set α) : Prop :=
  ∀ B ∈ blockers, (S ∩ B).Nonempty

theorem feasible_iff_hitting {α : Type*} (blockers : Set (Set α)) (S : Set α) :
    Feasible blockers S ↔ ∀ B ∈ blockers, ∃ x, x ∈ S ∧ x ∈ B := by
  constructor
  · intro h B hB
    obtain ⟨x, hxS, hxB⟩ := h B hB
    exact ⟨x, hxS, hxB⟩
  · intro h B hB
    obtain ⟨x, hxS, hxB⟩ := h B hB
    exact ⟨x, hxS, hxB⟩

theorem feasible_mono {α : Type*} {blockers : Set (Set α)} {S T : Set α}
    (hST : S ⊆ T) (hS : Feasible blockers S) : Feasible blockers T := by
  intro B hB
  obtain ⟨x, hxS, hxB⟩ := hS B hB
  exact ⟨x, hST hxS, hxB⟩

theorem not_feasible_of_disjoint {α : Type*} {blockers : Set (Set α)}
    {S B : Set α} (hB : B ∈ blockers) (hdis : Disjoint S B) :
    ¬ Feasible blockers S := by
  intro h
  obtain ⟨x, hxS, hxB⟩ := h B hB
  exact Set.disjoint_left.mp hdis hxS hxB

theorem feasible_univ {α : Type*} {blockers : Set (Set α)}
    (h : ∀ B ∈ blockers, B.Nonempty) : Feasible blockers Set.univ := by
  intro B hB
  obtain ⟨x, hxB⟩ := h B hB
  exact ⟨x, Set.mem_univ x, hxB⟩

end CollatzConjecture.BlockerHitting
