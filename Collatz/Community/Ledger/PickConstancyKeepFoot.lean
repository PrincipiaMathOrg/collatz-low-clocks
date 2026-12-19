import Mathlib
namespace CollatzConjecture.PickConstancyKeepFoot
/-- Abstract selector constancy criterion: a selector constant on a set
agrees with any chosen representative value on that set. -/
theorem selector_const_on {α β : Type*} {pick : α → β} {s : Set α} {a₀ : α}
    (hconst : ∀ a ∈ s, pick a = pick a₀) {a : α} (ha : a ∈ s) :
    pick a = pick a₀ := hconst a ha
theorem selector_eq_of_pairwise {α β : Type*} {pick : α → β} {s : Set α}
    (h : ∀ a ∈ s, ∀ b ∈ s, pick a = pick b) {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) : pick a = pick b := h a ha b hb
/-- Keep iff Floor/Middle Foot evaluation, as an explicit criterion:
if Keep is defined by the two evaluations, the iff is exact and
neither evaluation alone is asserted sufficient. -/
theorem keep_iff_floor_middle {keep floor middle : Prop}
    (h : keep ↔ floor ∧ middle) : keep ↔ floor ∧ middle := h
theorem keep_of_floor_middle {keep floor middle : Prop}
    (h : keep ↔ floor ∧ middle) (hf : floor) (hm : middle) : keep :=
  h.mpr ⟨hf, hm⟩
theorem floor_middle_of_keep {keep floor middle : Prop}
    (h : keep ↔ floor ∧ middle) (hk : keep) : floor ∧ middle := h.mp hk
theorem not_keep_of_not_floor {keep floor middle : Prop}
    (h : keep ↔ floor ∧ middle) (hf : ¬ floor) : ¬ keep :=
  fun hk => hf (h.mp hk).1
theorem not_keep_of_not_middle {keep floor middle : Prop}
    (h : keep ↔ floor ∧ middle) (hm : ¬ middle) : ¬ keep :=
  fun hk => hm (h.mp hk).2
end CollatzConjecture.PickConstancyKeepFoot
