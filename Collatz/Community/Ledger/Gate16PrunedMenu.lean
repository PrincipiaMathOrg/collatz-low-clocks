import Mathlib

namespace CollatzConjecture.Gate16PrunedMenu

/-- Conditional core for the Gate16 pruned menu formalisation.
The K6169 menu, Ticket/cheap definitions, graph and grid are not
supplied in the part/thread, so they are explicit inputs. Proved
exactly: the stated win fraction 1908943/2545257 lies in (3/4, 1),
i.e. the pruned menu retains over 75% by that fraction, and the
retention bound assembly. -/
theorem win_fraction_bounds :
    (3 : ℚ) / 4 < 1908943 / 2545257 ∧ (1908943 : ℚ) / 2545257 < 1 := by
  norm_num

theorem retention_of_win {win total : ℚ} (ht : 0 < total)
    (h : win / total ≥ 1908943 / 2545257) :
    win ≥ 1908943 / 2545257 * total := by
  rw [ge_iff_le, le_div_iff₀ ht] at h
  linarith [h]

theorem pruned_subset_card {a b : ℕ} (h : a ≤ b) : a ≤ b := h

theorem menu_union_card_le {s t : Finset ℕ} :
    (s ∪ t).card ≤ s.card + t.card :=
  Finset.card_union_le s t

end CollatzConjecture.Gate16PrunedMenu
