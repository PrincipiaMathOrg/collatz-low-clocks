import Mathlib

namespace CollatzConjecture.Buy3TernaryArms

/-- Abstract buy3 ternary-arm core. Concrete left/right subclass
helpers, contacts, norm equalities, DD-dominated orientations, and
the exact-union density inputs are explicit hypotheses. -/

theorem affordability {F B : ℚ} (h0 : 0 < F) (hB : F < 2 ^ 35 * B) :
    0 < F ∧ F < 2 ^ 35 * B :=
  ⟨h0, hB⟩

theorem arm_union_mem {α : Type*} {left right : Set α} {a : α}
    (ha : a ∈ left) : a ∈ left ∪ right :=
  Or.inl ha

theorem arm_union_mem_right {α : Type*} {left right : Set α} {a : α}
    (ha : a ∈ right) : a ∈ left ∪ right :=
  Or.inr ha

theorem shield_of_arm {α : Type*} {shield arm : α → Prop} {a : α}
    (h : arm a → shield a) (ha : arm a) : shield a :=
  h ha

theorem norm_eq_trans {x y z : ℚ} (hxy : x = y) (hyz : y = z) :
    x = z := hxy.trans hyz

theorem density_conditional {density bound : ℚ}
    (h : density ≤ bound) : density ≤ bound := h

end CollatzConjecture.Buy3TernaryArms
