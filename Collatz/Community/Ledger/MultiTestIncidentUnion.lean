-- MultiTestIncidentUnion.lean
-- Multi-test incident-union pruning under arbitrary graph coarsening
-- (lean-331ff876eb29). Generic finite form of the retention argument behind
-- second.py in findings note n-8b73d4111d: given finitely many seed tests,
-- each with a separated buyer color pair (lo t ≠ hi t) obtained by contracting
-- base edges (colorings identify both endpoints of every base edge), and each
-- extra index contributing two endpoint colors per test, if no index directly
-- bridges every seed test, then any two indices that jointly yield a buyer
-- path in every seed test both touch a buyer color at some seed (both lie in
-- the incident union U), and at least one touches the upper color hi at the
-- first seed. Hence excluding first-seed upper anchors × U suffices, for any
-- (even noninjective) coloring.
--
-- "Yields a path at test t" for two indices is the classification from
-- n-8b73d4111d: "one added edge must bridge C and E or two must form C-X-E"
-- (a shortest buyer path in the contracted quotient uses at most the two
-- added edges). No graph components are computed; everything is equality of
-- endpoint colors. The empty seed case is vacuous (a chosen first seed
-- t₀ ∈ T is part of the statement); the one-index case i = j is included,
-- since worksAt i i t forces bridgesAt i t, contradicting the hypothesis.
import Mathlib

namespace CollatzConjecture.MultiTestIncidentUnion

variable {ι κ α : Type*}

/-- Index `i` at test `t` touches the upper buyer color. -/
abbrev touchesHiAt (hi : ι → κ) (ea eb : ι → α → κ) (i : α) (t : ι) : Prop :=
  ea t i = hi t ∨ eb t i = hi t

/-- Index `i` at test `t` touches the lower buyer color. -/
abbrev touchesLoAt (lo : ι → κ) (ea eb : ι → α → κ) (i : α) (t : ι) : Prop :=
  ea t i = lo t ∨ eb t i = lo t

/-- Index `i` at test `t` touches at least one buyer color. -/
abbrev touchesAt (lo hi : ι → κ) (ea eb : ι → α → κ) (i : α) (t : ι) : Prop :=
  touchesLoAt lo ea eb i t ∨ touchesHiAt hi ea eb i t

/-- Index `i` directly bridges the buyer pair at test `t`. -/
abbrev bridgesAt (lo hi : ι → κ) (ea eb : ι → α → κ) (i : α) (t : ι) : Prop :=
  (ea t i = lo t ∧ eb t i = hi t) ∨ (ea t i = hi t ∧ eb t i = lo t)

/-- The two indices share an endpoint color at test `t` (the middle X). -/
abbrev shareAt (ea eb : ι → α → κ) (i j : α) (t : ι) : Prop :=
  ∃ x : κ, (ea t i = x ∨ eb t i = x) ∧ (ea t j = x ∨ eb t j = x)

/-- The pair `i, j` yields a buyer path at test `t`: a direct bridge by one
index, or a chain `lo -- i -- X -- j -- hi` in either orientation. -/
abbrev worksAt (lo hi : ι → κ) (ea eb : ι → α → κ) (i j : α) (t : ι) : Prop :=
  bridgesAt lo hi ea eb i t ∨ bridgesAt lo hi ea eb j t ∨
    (touchesLoAt lo ea eb i t ∧ touchesHiAt hi ea eb j t ∧ shareAt ea eb i j t) ∨
    (touchesLoAt lo ea eb j t ∧ touchesHiAt hi ea eb i t ∧ shareAt ea eb i j t)

theorem touchesHiAt_of_bridgesAt {lo hi : ι → κ} {ea eb : ι → α → κ} {i : α} {t : ι}
    (h : bridgesAt lo hi ea eb i t) : touchesHiAt hi ea eb i t := by
  rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact Or.inr h2
  · exact Or.inl h1

theorem touchesAt_of_bridgesAt {lo hi : ι → κ} {ea eb : ι → α → κ} {i : α} {t : ι}
    (h : bridgesAt lo hi ea eb i t) : touchesAt lo hi ea eb i t :=
  Or.inr (touchesHiAt_of_bridgesAt h)

/-- At any single test where the pair works, at least one index touches the
upper buyer color: a bridge touches it, and in a chain the second edge does. -/
theorem touchesHiAt_of_worksAt {lo hi : ι → κ} {ea eb : ι → α → κ} {i j : α} {t : ι}
    (h : worksAt lo hi ea eb i j t) :
    touchesHiAt hi ea eb i t ∨ touchesHiAt hi ea eb j t := by
  rcases h with h | h | ⟨-, h2, -⟩ | ⟨-, h2, -⟩
  · exact Or.inl (touchesHiAt_of_bridgesAt h)
  · exact Or.inr (touchesHiAt_of_bridgesAt h)
  · exact Or.inr h2
  · exact Or.inl h2

theorem shareAt_comm {ea eb : ι → α → κ} {i j : α} {t : ι}
    (h : shareAt ea eb i j t) : shareAt ea eb j i t := by
  obtain ⟨x, hx1, hx2⟩ := h
  exact ⟨x, hx2, hx1⟩

/-- `worksAt` does not depend on the order of the two indices. -/
theorem worksAt_comm {lo hi : ι → κ} {ea eb : ι → α → κ} {i j : α} {t : ι}
    (h : worksAt lo hi ea eb i j t) : worksAt lo hi ea eb j i t := by
  rcases h with h | h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, shareAt_comm h3⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, shareAt_comm h3⟩))

/-- If the pair works at every seed test and no index bridges every seed test,
then each member touches a buyer color at some seed. Otherwise the other
member would bridge every seed test. -/
theorem exists_touchesAt_of_forall_worksAt {lo hi : ι → κ} {ea eb : ι → α → κ}
    (T : Finset ι)
    (hno : ∀ i : α, ¬ ∀ t ∈ T, bridgesAt lo hi ea eb i t)
    {i j : α} (hworks : ∀ t ∈ T, worksAt lo hi ea eb i j t) :
    (∃ t ∈ T, touchesAt lo hi ea eb i t) ∧ (∃ t ∈ T, touchesAt lo hi ea eb j t) := by
  classical
  have key : ∀ {u v : α}, (∀ t ∈ T, worksAt lo hi ea eb u v t) →
      ∃ t ∈ T, touchesAt lo hi ea eb u t := by
    intro u v huv
    by_contra hu
    apply hno v
    intro t ht
    have hnu : ¬ touchesAt lo hi ea eb u t := fun h => hu ⟨t, ht, h⟩
    rcases huv t ht with h | h | ⟨h1, -, -⟩ | ⟨-, h1, -⟩
    · exact absurd (touchesAt_of_bridgesAt h) hnu
    · exact h
    · exact absurd (Or.inl h1) hnu
    · exact absurd (Or.inr h1) hnu
  exact ⟨key hworks, key (fun t ht => worksAt_comm (hworks t ht))⟩

/-- Multi-test incident-union pruning: any two indices yielding buyer paths in
every seed test both belong to the incident union U (each touches a buyer
color at some seed), and at least one touches the upper color at the chosen
first seed `t₀`. The buyer separation `lo t ≠ hi t` is the coloring
hypothesis (buyer pairs are separated); the conclusion is pure endpoint
equality logic and is also correct for noninjective colorings. -/
theorem incidentUnion_pruning {lo hi : ι → κ} {ea eb : ι → α → κ}
    (T : Finset ι) (t₀ : ι) (ht₀ : t₀ ∈ T)
    (_hne : ∀ t ∈ T, lo t ≠ hi t)
    (hno : ∀ i : α, ¬ ∀ t ∈ T, bridgesAt lo hi ea eb i t)
    (i j : α) (hworks : ∀ t ∈ T, worksAt lo hi ea eb i j t) :
    (∃ t ∈ T, touchesAt lo hi ea eb i t) ∧
    (∃ t ∈ T, touchesAt lo hi ea eb j t) ∧
    (touchesHiAt hi ea eb i t₀ ∨ touchesHiAt hi ea eb j t₀) := by
  refine ⟨?_, ?_, touchesHiAt_of_worksAt (hworks t₀ ht₀)⟩
  · exact (exists_touchesAt_of_forall_worksAt T hno hworks).1
  · exact (exists_touchesAt_of_forall_worksAt T hno hworks).2

/-- Anchor form: a successful pair consists of a first-seed upper anchor and
a member of the incident union U. So it suffices to exclude
first-seed upper anchors × U. -/
theorem incidentUnion_anchor_form {lo hi : ι → κ} {ea eb : ι → α → κ}
    (T : Finset ι) (t₀ : ι) (ht₀ : t₀ ∈ T)
    (hne : ∀ t ∈ T, lo t ≠ hi t)
    (hno : ∀ i : α, ¬ ∀ t ∈ T, bridgesAt lo hi ea eb i t)
    (i j : α) (hworks : ∀ t ∈ T, worksAt lo hi ea eb i j t) :
    (touchesHiAt hi ea eb i t₀ ∧ ∃ t ∈ T, touchesAt lo hi ea eb j t) ∨
    (touchesHiAt hi ea eb j t₀ ∧ ∃ t ∈ T, touchesAt lo hi ea eb i t) := by
  obtain ⟨hi_mem, hj_mem, hup⟩ :=
    incidentUnion_pruning T t₀ ht₀ hne hno i j hworks
  rcases hup with h | h
  · exact Or.inl ⟨h, hj_mem⟩
  · exact Or.inr ⟨h, hi_mem⟩

end CollatzConjecture.MultiTestIncidentUnion
