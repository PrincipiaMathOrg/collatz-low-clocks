import Collatz.Community.Ledger.Row314ResidualBuyerRank

namespace CollatzConjecture.Row314SourceParent82

open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source Live live_facts)

/-- A row-314 Source index has Height-1 buyer form at the Guarded rank:
its parent is `82` modulo `576`. This is the `Source`-indexed form of
the landed `Row314ResidualBuyerRank.live_facts`. -/
theorem source_parent_mod576 {h : ℕ} (src : Source h) :
    parent h % 576 = 82 :=
  (live_facts (show Live (parent h) from ⟨h, rfl, src⟩)).1

/-- The same statement with the buyer written as `82 + 576 * u`, the
Height-1 board parametrization. -/
theorem source_parent_eq {h : ℕ} (src : Source h) :
    ∃ u, parent h = 82 + 576 * u := by
  have hmod := source_parent_mod576 src
  exact ⟨parent h / 576, by omega⟩

/-- Since `parent h = 82 + 288 * h`, the buyer congruence forces the
Source index itself to be even. -/
theorem source_even {h : ℕ} (src : Source h) : h % 2 = 0 := by
  have hmod := source_parent_mod576 src
  unfold parent at hmod
  omega

/-- Conversely, every even index gives the buyer congruence; the
congruence alone does not give `Source`. -/
theorem parent_mod576_of_even {h : ℕ} (heven : h % 2 = 0) :
    parent h % 576 = 82 := by
  unfold parent
  omega

theorem parent_mod576_iff_even (h : ℕ) :
    parent h % 576 = 82 ↔ h % 2 = 0 := by
  unfold parent
  omega

end CollatzConjecture.Row314SourceParent82
