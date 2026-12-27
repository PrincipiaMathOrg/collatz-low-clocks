import Collatz.Community.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314OriginalBuyerSupport

open Row314CommonRank (Below parent)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Active Inv Valid)
open Row314OwnTwoLift (OwnOne)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeLowPairRank (Q)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

noncomputable abbrev Marked : ℕ → Prop := Discounted

/-- The exact legacy callback forces ownership at the failed buyer itself. -/
theorem active_own {b : ℕ} (a : Active old b) : OwnOne b := by
  obtain ⟨h, rfl, _, cb, _, _⟩ := Row314CriticalOriginal.critical a
  exact Row314CostedPointed.only_height_one cb

/-- This is the case analysis in the original two-price theorem, retaining
the two source predicates before reducing them to the price alternatives. -/
theorem active_support {b : ℕ} (a : Active old b) :
    OwnOne b ∧ (Marked b ∨ Shield b) := by
  classical
  obtain ⟨h, rfl, _, cb, _, _⟩ := Row314CriticalOriginal.critical a
  have own := Row314CostedPointed.only_height_one cb
  refine ⟨own, ?_⟩
  by_cases hit : Discounted (parent h)
  · exact Or.inl hit
  · right
    rcases (cb.resolve_right hit).1.1 with ⟨_, held⟩ | ⟨five, _⟩
    · exact held
    · have phase := own.1
      change (82 + 288 * h) % 576 = 82 at phase
      omega

theorem of_not_own {b : ℕ} {P : ℕ → Prop} (valid : Valid b)
    (outside : ¬ OwnOne b) (inv : Inv P) (below : Below old P b) : Q P b :=
  Classical.byContradiction fun bad =>
    outside (active_own ⟨valid, P, inv, below, bad⟩)

theorem of_excluded {b : ℕ} {P : ℕ → Prop} (valid : Valid b)
    (excluded : (¬ OwnOne b) ∨ ((¬ Marked b) ∧ (¬ Shield b)))
    (inv : Inv P) (below : Below old P b) : Q P b := by
  apply Classical.byContradiction
  intro bad
  have a : Active old b := ⟨valid, P, inv, below, bad⟩
  obtain ⟨own, markOrShield⟩ := active_support a
  exact excluded.elim (fun off => off own)
    (fun off => markOrShield.elim off.1 off.2)

end CollatzConjecture.Row314OriginalBuyerSupport

#print axioms CollatzConjecture.Row314OriginalBuyerSupport.active_own
#print axioms CollatzConjecture.Row314OriginalBuyerSupport.active_support
#print axioms CollatzConjecture.Row314OriginalBuyerSupport.of_not_own
#print axioms CollatzConjecture.Row314OriginalBuyerSupport.of_excluded
