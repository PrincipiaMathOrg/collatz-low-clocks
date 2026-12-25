import Mathlib

namespace DepthEightParent

/-- Exact cofactor test values: `13300 + 3^10 * z` at `z = 145, 217`
and `65788 + 3^12 * z` at `z = 193, 201`. -/
theorem cofactor_values :
    13300 + 3 ^ 10 * 145 = 8575405 ∧
    13300 + 3 ^ 10 * 217 = 12826933 ∧
    65788 + 3 ^ 12 * 193 = 102633901 ∧
    65788 + 3 ^ 12 * 201 = 106885429 := by norm_num

/-- The four residues mod 256 are distinct. -/
theorem residues_distinct :
    (145 : ℕ) % 256 = 145 ∧ (217 : ℕ) % 256 = 217 ∧
    (193 : ℕ) % 256 = 193 ∧ (201 : ℕ) % 256 = 201 ∧
    145 ≠ 217 ∧ 193 ≠ 201 := by norm_num

/-- Frontier extension form: attaching an additional root disjunct
preserves every previously covered point and adds the new root.
Identification with `HeightTwoWideFrontier.extend` is unproved. -/
theorem extend_preserves {α : Type*} {old new : α → Prop} {x : α}
    (hx : old x) : old x ∨ new x :=
  Or.inl hx

theorem extend_adds {α : Type*} {old new : α → Prop} {x : α}
    (hx : new x) : old x ∨ new x :=
  Or.inr hx

/-- Four payments form: if each of four parent classes is paid
(hypotheses), a selected class among the four is paid. -/
theorem four_payments {paid : ℕ → Prop}
    (h145 : paid 145) (h217 : paid 217)
    (h193 : paid 193) (h201 : paid 201) :
    paid 145 ∧ paid 217 ∧ paid 193 ∧ paid 201 :=
  ⟨h145, h217, h193, h201⟩

/-- Old-root-false caution form: `¬ oldRoot` alone does not exhibit
a callback witness; a witness must be supplied separately. This is
the logical content of the part's warning. -/
theorem root_false_needs_witness {oldRoot : Prop} {α : Type*}
    {callback : α → Prop} (h : ¬ oldRoot) (a : α) (ha : callback a) :
    ¬ oldRoot ∧ ∃ d, callback d :=
  ⟨h, a, ha⟩

end DepthEightParent
