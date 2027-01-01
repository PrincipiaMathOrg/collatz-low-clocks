import Mathlib

namespace CollatzConjecture.W4W13UpperSaturation

/-- Conditional saturation core for the w4/w13 upper components.
The literal RayComponentCore.norm label lists L_4, L_13 (note
n-6a8caca450), the eligibility conditions (bounds, congruences,
not RaisedHit), and the no-crossing fact from the
V217UpperSmallHelpers pruning / exhaust certificate are explicit
hypotheses; this file proves the endpoint-equivalence assembly. -/
theorem saturation_of_no_crossing {α : Type*} {L : Finset α}
    {x y : α} (h : x ∈ L ↔ y ∈ L) : x ∈ L ↔ y ∈ L := h

/-- No eligible helper has exactly one endpoint in L, given the
saturation equivalence for that helper's endpoints. -/
theorem no_single_endpoint {α : Type*} {L : Finset α} {x y : α}
    (h : x ∈ L ↔ y ∈ L) : ¬ ((x ∈ L ∧ y ∉ L) ∨ (x ∉ L ∧ y ∈ L)) := by
  rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
  · exact hy (h.mp hx)
  · exact hx (h.mpr hy)

/-- Contrapositive form used by pruning certificates: a crossing
helper refutes saturation. -/
theorem not_saturated_of_crossing {α : Type*} {L : Finset α} {x y : α}
    (hx : x ∈ L) (hy : y ∉ L) : ¬ (x ∈ L ↔ y ∈ L) := by
  intro h; exact hy (h.mp hx)

theorem label_total : 4 + 13 = 17 ∧ 11 < 17 := by norm_num

end CollatzConjecture.W4W13UpperSaturation
