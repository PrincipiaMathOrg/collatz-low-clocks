import Collatz.Community.Ledger.Row314Gate20FirstLastHull
import Collatz.Community.Ledger.Row314Gate20HullPack00

namespace CollatzConjecture.Row314Gate20LastTileComplete

open Row314BoardOriginalRemaining (Family Required)
open Row314CertifiedBudgetRank (Supports)
open Row314CrossedFloorBatchCriterion (weight)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

theorem supports (v : ℕ) : Supports weight
    (10512472764178 + 14089640214528*v) (weight (10512472764178 + 14089640214528*v)) := by
  have e : 10512472764178 + 14089640214528*v =
      385543859986 + 440301256704*(23+32*v) := by omega
  rw [e]
  exact Row314Gate20PaidOn.supports Row314Gate20Shards.hull0 _ (by omega)

theorem family {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) : Family P 19 := by
  apply (Row314Gate20FirstLastHull.family_iff inv).mpr
  intro v _ _ _ _ below
  change Below weight P (82+288*(2*(18250820771+24461180928*v))) at below
  change Q P (82+288*(2*(18250820771+24461180928*v)))
  have h : 82+288*(2*(18250820771+24461180928*v)) = 10512472764178 + 14089640214528*v := by omega
  rw [h] at below ⊢
  exact supports v P inv below

#print axioms supports
#print axioms family
end CollatzConjecture.Row314Gate20LastTileComplete
