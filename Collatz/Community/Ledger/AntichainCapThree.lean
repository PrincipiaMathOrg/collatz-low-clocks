import Mathlib.Tactic

/-!
# Marked antichain cap of three: abstract core

Conditional core of the Row314 marked-antichain certification.
The packed book / selector certificates (width 6: 16 cells,
width 5: 292 compatible five-form cells, width 4: 3,700 compatible
four-form cells) are inputs not formalized here.  What is proved:
the exact cell-count arithmetic, and the general criterion that if
every 4-element subset of a marked set contains a comparable pair
(the conclusion the cell checks supply), then every antichain in it
has cardinality at most 3.
-/

namespace CollatzConjecture.AntichainCapThree

/-- Exact cell counts by width, as stated in the part goal. -/
theorem cell_counts : 16 + 292 + 3700 = 4008 := by norm_num

theorem width6_cells : 2 ^ 4 = 16 := by norm_num

/-- An antichain for a relation `r` (no two distinct elements
related in either direction). -/
def IsAntichain {α : Type*} (r : α → α → Prop) (s : Finset α) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ r a b ∧ ¬ r b a

/-- Cap criterion: if every 4-element subset of the ambient marked
set contains a comparable pair, every antichain has card ≤ 3.
The cell certificates are exactly what supplies the hypothesis
for actual SourceLeaf marked sets. -/
theorem antichain_card_le_three {α : Type*} [DecidableEq α]
    (r : α → α → Prop) (s : Finset α) (hanti : IsAntichain r s)
    (h4 : ∀ t : Finset α, t ⊆ s → t.card = 4 →
      ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ (r a b ∨ r b a)) :
    s.card ≤ 3 := by
  by_contra h
  push_neg at h
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ s.card)
  obtain ⟨a, hat, b, hbt, hab, hcomp⟩ := h4 t hts htcard
  have := hanti a (hts hat) b (hts hbt) hab
  rcases hcomp with hc | hc
  · exact this.1 hc
  · exact this.2 hc

/-- Width-band form: if the comparable-pair property holds on each
of three width bands covering `s`, the cap applies.  (The three
bands are the width 6 / 5 / 4 cell families.) -/
theorem cap_of_three_bands {α : Type*} [DecidableEq α]
    (r : α → α → Prop) (s : Finset α) (hanti : IsAntichain r s)
    (hband : ∀ t : Finset α, t ⊆ s → t.card = 4 →
      ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ (r a b ∨ r b a)) :
    s.card ≤ 3 :=
  antichain_card_le_three r s hanti hband

/-- Primitive occurrence injectivity gives the lower-width bound:
an injective marking of an antichain into a 3-element type caps
its cardinality at 3. -/
theorem cap_of_injective_marking {α : Type*} (s : Finset α)
    (mark : α → Fin 3) (hinj : Set.InjOn mark s) :
    s.card ≤ 3 := by
  have h := Finset.card_le_card_of_injOn mark
    (fun a _ => Finset.mem_univ (mark a)) hinj
  simpa using h

end CollatzConjecture.AntichainCapThree
