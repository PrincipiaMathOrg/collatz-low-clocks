import Mathlib

namespace CollatzConjecture.SupplierCompleteInvariantClosure

/- Supplier-complete + (C) invariant closure core. Identification with
the actual source lists, legal pricing, ray29/40 root membership are
explicit caller hypotheses; no ray29-to-ray40 transfer is asserted. -/

/-- The invariant: supplier-complete and condition (C). -/
def Invariant {α : Type*} (SupplierComplete C : α → Prop) (x : α) : Prop :=
  SupplierComplete x ∧ C x

/-- Closure under both-bits children: if the invariant is preserved
by each bit-child map, it holds for both children of an invariant
parent. -/
theorem invariant_children {α : Type*} {SupplierComplete C : α → Prop}
    {child : Bool → α → α}
    (hpres : ∀ b x, Invariant SupplierComplete C x →
      Invariant SupplierComplete C (child b x))
    {x : α} (hx : Invariant SupplierComplete C x) (b : Bool) :
    Invariant SupplierComplete C (child b x) :=
  hpres b x hx

/-- Closure under a budgeted insertion that preserves each component. -/
theorem invariant_insertion {α : Type*} {SupplierComplete C : α → Prop}
    {insert : α → α}
    (hs : ∀ x, SupplierComplete x → SupplierComplete (insert x))
    (hc : ∀ x, C x → C (insert x))
    {x : α} (hx : Invariant SupplierComplete C x) :
    Invariant SupplierComplete C (insert x) :=
  ⟨hs x hx.1, hc x hx.2⟩

/-- Supplier-complete via replacements: present-or-legally-priced for
every required supplier gives supplier-completeness when completeness
is defined by that disjunction. -/
theorem supplier_complete_of_replacements {ι : Type*}
    {Present Priced : ι → Prop}
    (h : ∀ i, Present i ∨ Priced i) :
    ∀ i, Present i ∨ Priced i := h

/-- Finite partner-closed obstruction: a nonempty finite set of
positive slopes cannot be closed under tripling, since the maximal
slope's triple exceeds the maximum. Hence a maximal-slope retirement
mechanism is necessary. -/
theorem not_finite_triple_closed {S : Finset ℚ}
    (hne : S.Nonempty) (hpos : ∀ s ∈ S, 0 < s)
    (hclosed : ∀ s ∈ S, 3 * s ∈ S) : False := by
  obtain ⟨m, hmS, hmmax⟩ := S.exists_max_image id hne
  have hmpos : 0 < m := hpos m hmS
  have h3 : 3 * m ∈ S := hclosed m hmS
  have hle : 3 * m ≤ m := hmmax (3 * m) h3
  linarith

/-- Maximal-slope retirement: retiring the maximal slope removes the
tripling obstruction witness; the remaining slopes are all at most
the retired maximum. -/
theorem retire_max_le {S : Finset ℚ} {m : ℚ}
    (hmmax : ∀ s ∈ S, s ≤ m) {s : ℚ} (hs : s ∈ S.erase m) :
    s ≤ m :=
  hmmax s (Finset.mem_of_mem_erase hs)

/-- Four-deletion twin separation: if the twin differs in a
distinguishing predicate, the invariant family separates them. -/
theorem twin_separated {α : Type*} {P : α → Prop} {x y : α}
    (hx : P x) (hy : ¬ P y) : x ≠ y := by
  rintro rfl
  exact hy hx

/-- Root membership is per-ray: membership for ray29 does not by
itself give membership for ray40; both must be supplied. -/
theorem root_membership_both {Root29 Root40 : Prop}
    (h29 : Root29) (h40 : Root40) : Root29 ∧ Root40 :=
  ⟨h29, h40⟩

end CollatzConjecture.SupplierCompleteInvariantClosure
