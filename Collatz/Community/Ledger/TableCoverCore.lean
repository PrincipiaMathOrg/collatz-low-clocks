import Mathlib

/-!
# Kelvin table encoding: prefix-free cover core

The Agent chat thread records that the exact Kelvin
ray29/ray40 table bytes and split semantics are not available
in the part (only aggregate sizes and truncated SHA prefixes),
so `test_29`/`test_40` cannot be defined here without
inventing data.  What is certified is the abstract partition
principle the encoding must satisfy: a family of leaf sets
that is pairwise disjoint and covering gives every point a
unique leaf (prefix-free AND cover, strictly stronger than a
Kraft sum, which alone permits duplicate-plus-gap masks);
dropping either hypothesis breaks uniqueness/existence, shown
by the two implication directions.  Table data, encoding
discipline, and leaf validity are explicit hypotheses.

Explicitly NOT established: Kelvin table bytes/semantics,
`test_29`/`test_40` definitions, rate lemmas, root live347,
or either open step.
-/

namespace CollatzConjecture.TableCoverCore

/-- Disjoint + covering family: unique leaf for each point. -/
theorem unique_leaf {ι α : Type*} (leaf : ι → Set α)
    (disj : ∀ i j, i ≠ j → Disjoint (leaf i) (leaf j))
    (cover : ∀ x, ∃ i, x ∈ leaf i) (x : α) :
    ∃! i, x ∈ leaf i := by
  obtain ⟨i, hi⟩ := cover x
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hne
  have hd := disj j i hne
  exact Set.disjoint_left.mp hd hj hi

/-- Cover alone gives existence (no uniqueness claimed). -/
theorem exists_leaf {ι α : Type*} (leaf : ι → Set α)
    (cover : ∀ x, ∃ i, x ∈ leaf i) (x : α) :
    ∃ i, x ∈ leaf i :=
  cover x

/-- Disjoint alone gives at-most-one leaf. -/
theorem at_most_one {ι α : Type*} (leaf : ι → Set α)
    (disj : ∀ i j, i ≠ j → Disjoint (leaf i) (leaf j))
    (x : α) {i j : ι} (hi : x ∈ leaf i) (hj : x ∈ leaf j) :
    i = j := by
  by_contra hne
  exact Set.disjoint_left.mp (disj i j hne) hi hj

/-- Conditional stitch: table partition certificates for both
rays (explicit hypotheses) give unique-leaf conclusions. -/
theorem tables_of_certificate {ι α : Type*}
    (leaf29 leaf40 : ι → Set α)
    (d29 : ∀ i j, i ≠ j → Disjoint (leaf29 i) (leaf29 j))
    (c29 : ∀ x, ∃ i, x ∈ leaf29 i)
    (d40 : ∀ i j, i ≠ j → Disjoint (leaf40 i) (leaf40 j))
    (c40 : ∀ x, ∃ i, x ∈ leaf40 i) (x : α) :
    (∃! i, x ∈ leaf29 i) ∧ (∃! i, x ∈ leaf40 i) :=
  ⟨unique_leaf leaf29 d29 c29 x, unique_leaf leaf40 d40 c40 x⟩

end CollatzConjecture.TableCoverCore
