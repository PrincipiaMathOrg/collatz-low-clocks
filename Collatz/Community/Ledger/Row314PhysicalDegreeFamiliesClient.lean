import Collatz.Community.Ledger.Row314PhysicalDegreeFamilies

namespace CollatzConjecture.Row314PhysicalDegreeFamiliesClient

open Row314PhysicalDegreeFamilies (Reading Duty first row)
open Row314BoardOriginalRemaining (Required Family Catalogued)
open Row314CrossedFloorBatchCriterion (Remaining)

theorem exact_address (i : Fin 40) (u : ℕ) :
    Reading i (82+576*u) ↔ ∃ t, u=(row i).start+(row i).stride*t :=
  Row314PhysicalDegreeFamilies.reading_iff i u

theorem unique_parent (u : ℕ) :
    ∃! i : Fin 40, Reading i (Row314CommonRank.parent (2*u)) := by
  rw [← Row314PhysicalDegreeFamilies.buyer_eq_parent]
  exact Row314PhysicalDegreeFamilies.unique_reading u

theorem point (u : ℕ) : Reading 38 (82+576*u) ↔ u=10224495779 := by
  rw [exact_address]
  change (∃ t : ℕ, u=10224495779+0*t) ↔ _
  simp

theorem ray_after_point (u : ℕ) :
    Reading 39 (82+576*u) ↔ ∃ t : ℕ, u=46916267171+36691771392*t :=
  exact_address 39 u

theorem point_excludes_ray : ¬Reading 39 (82+576*10224495779) := by
  rw [ray_after_point]
  omega

theorem axis_callback {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i : Fin 40) (hi : 34 ≤ i.val) (u : ℕ) (h : Reading i (82+576*u)) :
    Required P u := Row314PhysicalDegreeFamilies.funded_axis inv i hi u h

theorem all_readings {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ ∀ i : Fin 40, ∀ u : ℕ, Reading i (82+576*u) → Required P u :=
  Row314PhysicalDegreeFamilies.remaining_iff inv

theorem nineteen_readings {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (catalogue : ∀ i : Fin 34, Catalogued i → Family P i) :
    Remaining P ↔ ∀ i : Fin 34, ¬Catalogued i →
      ∀ u : ℕ, Reading (first i) (82+576*u) → Required P u :=
  Row314PhysicalDegreeFamilies.nineteen_iff inv catalogue

end CollatzConjecture.Row314PhysicalDegreeFamiliesClient
