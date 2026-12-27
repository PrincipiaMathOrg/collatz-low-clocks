import Collatz.Community.Ledger.Row314BoardM331NoBatchExtra
import Collatz.Community.Ledger.Row314BoardT31Exact
import Collatz.Community.Ledger.Row314BoardIssuerFullPrice

namespace CollatzConjecture.Row314BoardM331ExactPrice
open Row314BoardMarkedOrigin (stock issuer)
open Row314BoardPrefixRepresentatives (buyer markedIndex input)
open Row314BoardOriginalRemaining (Family Required)
open Row314BoardT31Exact (prefixIndex markedParameter)
open Row314NestedSiblingRule (Mark)
open Row314CrossedFloorBatchCriterion (weight)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

theorem mark_iff (s : ℕ) : Mark Extra (buyer (markedIndex s)) ↔
    ¬Row314PaidCrossed.PaidCrossed stock (issuer s) := by
  rw [Row314BoardOriginalMark.mark_iff]
  exact and_iff_left (Row314BoardM331NoBatchExtra.no_extra s)

theorem tile_mark_iff (k : ℕ) : Mark Extra (buyer (prefixIndex k)) ↔
    ∃ s, k=markedParameter s ∧ ¬Row314PaidCrossed.PaidCrossed stock (issuer s) := by
  rw [Row314BoardT31Exact.mark_iff]
  constructor
  · rintro ⟨s,rfl,live,_⟩; exact ⟨s,rfl,live⟩
  · rintro ⟨s,rfl,live⟩; exact ⟨s,rfl,live,Row314BoardM331NoBatchExtra.no_extra s⟩

theorem original_tile (P : ℕ → Prop) : Family P 28 ↔
    ∀ s, ¬Row314PaidCrossed.PaidCrossed stock (issuer s) → Required P (input (markedIndex s)) := by
  rw [Row314BoardT31Exact.family_iff]
  exact ⟨fun h s un => h s un (Row314BoardM331NoBatchExtra.no_extra s),fun h s un _ => h s un⟩

theorem physical {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (s : ℕ)
    (paid : Row314PaidCrossed.PaidCrossed stock (issuer s))
    (below : Row314CommonRank.Below weight P (buyer (markedIndex s))) :
    ThreeLowPairRank.Q P (buyer (markedIndex s)) :=
  Row314BoardIssuerFullPrice.from_purchase inv s (Or.inl paid) below

#print axioms mark_iff
#print axioms tile_mark_iff
#print axioms original_tile
#print axioms physical
end CollatzConjecture.Row314BoardM331ExactPrice
