import Mathlib.Tactic

namespace PairedCoverageUnionBound

open Finset

/-- Paired-cylinder coverage: the union of two cylinders covers at most
the sum of the two individual coverages. -/
theorem card_union_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∪ B).card ≤ A.card + B.card :=
  Finset.card_union_le A B

/-- Equality in the paired union bound holds iff the two cylinders are
disjoint (no double-counted residue). -/
theorem card_union_eq_iff_disjoint {α : Type*} [DecidableEq α]
    (A B : Finset α) :
    (A ∪ B).card = A.card + B.card ↔ Disjoint A B := by
  have h := Finset.card_union_add_card_inter A B
  constructor
  · intro heq
    have hinter : (A ∩ B).card = 0 := by omega
    rw [Finset.card_eq_zero] at hinter
    exact Finset.disjoint_iff_inter_eq_empty.mpr hinter
  · intro hdis
    have hinter : (A ∩ B).card = 0 := by
      rw [Finset.card_eq_zero]
      exact Finset.disjoint_iff_inter_eq_empty.mp hdis
    omega

/-- Family version: coverage of a finite family of cylinders is at most
the sum of the individual coverages. -/
theorem card_biUnion_le {α ι : Type*} [DecidableEq α]
    (s : Finset ι) (S : ι → Finset α) :
    (s.biUnion S).card ≤ ∑ i ∈ s, (S i).card :=
  Finset.card_biUnion_le

/-- Density coverage below `1` does not imply pointwise coverage:
any proper subfamily of residues leaves a residue uncovered, however
large its density.  This is the audit point for paired coverage:
a density estimate alone cannot discharge a pointwise residual
obligation. -/
theorem exists_uncovered_of_card_lt {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (h : A.card < Fintype.card α) :
    ∃ x : α, x ∉ A := by
  by_contra hcon
  push Not at hcon
  have : A = Finset.univ := Finset.eq_univ_of_forall hcon
  rw [this] at h
  simp at h

/-- Concrete countermodel: half-density coverage of a two-point residue
space still leaves a point uncovered. -/
theorem half_density_not_pointwise :
    ∃ A : Finset (Fin 2), A.card = 1 ∧ ∃ x : Fin 2, x ∉ A := by
  exact ⟨{0}, by decide, 1, by decide⟩

end PairedCoverageUnionBound
