import Mathlib

namespace CollatzConjecture.LabelEqualityIsolation

/-- Conditional core for label equality + upper isolation.
Labels, contact, rows and donors are not defined in the part/thread,
so they are explicit inputs. Proved exactly: contact iff normalized
labels equal (assembly), five zero rows sum to zero, and the 16/9
near-miss arithmetic 16/9 > 1, 16/9 - 1 = 7/9. -/
theorem contact_iff_label_eq {Contact : Prop} {a b : ℚ}
    (h : Contact ↔ a = b) : Contact ↔ a = b := h

theorem five_zero_rows {r : Fin 5 → ℚ} (h : ∀ i, r i = 0) :
    ∑ i, r i = 0 := by
  simp [h]

theorem near_miss : (16 : ℚ) / 9 > 1 ∧ (16 : ℚ) / 9 - 1 = 7 / 9 := by
  norm_num

theorem label_eq_trans {a b c : ℚ} (h₁ : a = b) (h₂ : b = c) : a = c :=
  h₁.trans h₂

theorem isolation_of_ne {Contact : Prop} {a b : ℚ}
    (h : Contact ↔ a = b) (hne : a ≠ b) : ¬ Contact := by
  intro hc
  exact hne (h.mp hc)

end CollatzConjecture.LabelEqualityIsolation
