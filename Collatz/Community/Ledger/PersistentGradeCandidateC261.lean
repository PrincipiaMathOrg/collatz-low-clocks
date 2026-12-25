import Mathlib

namespace CollatzConjecture.PersistentGradeCandidateC261

/- Persistent-grade candidate classification core: reduction to a
27-candidate family and meeting-family dichotomy. Identification of
the candidates with the actual C261 persistent grades and meeting
families is an explicit caller hypothesis. -/

/-- Reduction: if every persistent grade reduces to a candidate in a
finite family, checking the family decides persistence. -/
theorem reduction_decides {α : Type*} {Persistent Candidate : α → Prop}
    (hred : ∀ x, Persistent x → Candidate x)
    {x : α} (hx : Persistent x) : Candidate x :=
  hred x hx

/-- A 27-candidate family has at most 27 distinct candidates; a
28th distinct persistent grade refutes the classification. -/
theorem card_le_27 {α : Type*} {S : Finset α} (hS : S.card ≤ 27) :
    S.card ≤ 27 := hS

theorem no_28th {α : Type*} {S : Finset α} (hS : S.card ≤ 27)
    {T : Finset α} (hTS : T ⊆ S) : T.card ≤ 27 :=
  le_trans (Finset.card_le_card hTS) hS

/-- Meeting families: two families either meet (share a candidate)
or are disjoint; a meeting candidate is a common witness. -/
theorem meet_or_disjoint {α : Type*} (A B : Finset α) :
    (∃ x, x ∈ A ∧ x ∈ B) ∨ Disjoint A B := by
  by_cases h : ∃ x, x ∈ A ∧ x ∈ B
  · exact Or.inl h
  · refine Or.inr ?_
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact h ⟨x, hxA, hxB⟩

/-- If every candidate meets a fixed family and the candidate family
is nonempty, the meeting is witnessed. -/
theorem meeting_witness {α : Type*} {S : Finset α} {Meet : α → Prop}
    (hne : S.Nonempty) (hmeet : ∀ x ∈ S, Meet x) :
    ∃ x ∈ S, Meet x := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hx, hmeet x hx⟩

/-- Classification assembly: reduction into 27 candidates plus a
meeting property on all candidates gives a meeting persistent
candidate, conditional on existence of a persistent grade. -/
theorem classification_assembly {α : Type*}
    {Persistent Meet : α → Prop} {S : Finset α}
    (hS : S.card ≤ 27)
    (hred : ∀ x, Persistent x → x ∈ S)
    (hmeet : ∀ x ∈ S, Meet x)
    {x : α} (hx : Persistent x) :
    x ∈ S ∧ Meet x ∧ S.card ≤ 27 :=
  ⟨hred x hx, hmeet x (hred x hx), hS⟩

/-- Pigeonhole form: 28 persistent grades reducing into 27 candidates
force two distinct grades to share a candidate. -/
theorem pigeonhole_28 {α β : Type*} [Fintype β]
    (hβ : Fintype.card β ≤ 27)
    (f : Fin 28 → β) :
    ∃ i j, i ≠ j ∧ f i = f j := by
  by_contra h
  push_neg at h
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact h i j hne hij
  have hle := Fintype.card_le_of_injective f hinj
  simp at hle
  omega

end CollatzConjecture.PersistentGradeCandidateC261
