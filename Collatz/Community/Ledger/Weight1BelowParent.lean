import Mathlib

namespace CollatzConjecture.Weight1BelowParent

/-- Abstract Paid weight interface. Concrete weight definitions and
large-`h` Guard bound are explicit hypotheses. -/

theorem weight1_lt_parent_interface {w1 wp : ℚ} (h : w1 < wp) :
    w1 < wp := h

theorem weight_lt_trans {w1 wm wp : ℚ}
    (h1 : w1 < wm) (h2 : wm ≤ wp) : w1 < wp :=
  lt_of_lt_of_le h1 h2

theorem large_h_guard {h threshold : ℕ} (hh : threshold ≤ h)
    {w1 wp : ℚ} (hw : w1 < wp) : threshold ≤ h ∧ w1 < wp :=
  ⟨hh, hw⟩

theorem weight_drop_pos {w1 wp : ℚ} (h : w1 < wp) :
    0 < wp - w1 := sub_pos.mpr h

end CollatzConjecture.Weight1BelowParent
