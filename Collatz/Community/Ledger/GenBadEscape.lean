import Mathlib

namespace CollatzConjecture.GenBadEscape

/-- GenBad escape core (conditional interface): if every GenBad point
escapes in one step into the good set (`hesc`), then no GenBad point
is a fixed point, and iterating escape reaches good in ≤1 step.
Identifying GenBad/W_eo/H1/H2 with `Bad`/`Good`/`f` is unproved. -/
theorem genbad_escape {α : Type*} {Bad Good : α → Prop} {f : α → α}
    (hesc : ∀ x, Bad x → Good (f x))
    (hdisj : ∀ x, Bad x → ¬ Good x) :
    (∀ x, Bad x → f x ≠ x) ∧ (∀ x, Bad x → ∃ y, Good y ∧ y = f x) := by
  constructor
  · intro x hx hfx
    exact hdisj x hx (hfx ▸ hesc x hx)
  · intro x hx
    exact ⟨f x, hesc x hx, rfl⟩

/-- Conditional H2 form: under hypothesis H2 (escape holds whenever
H1 entry decay holds), H1 implies no GenBad fixed point. -/
theorem genbad_escape_of_h2 {α : Type*} {Bad Good : α → Prop} {f : α → α}
    {H1 : Prop}
    (h2 : H1 → ∀ x, Bad x → Good (f x))
    (hdisj : ∀ x, Bad x → ¬ Good x)
    (h1 : H1) :
    ∀ x, Bad x → f x ≠ x :=
  (genbad_escape (h2 h1) hdisj).1

end CollatzConjecture.GenBadEscape
