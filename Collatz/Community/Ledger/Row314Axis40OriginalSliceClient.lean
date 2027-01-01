import Collatz.Community.Ledger.Row314Axis40OriginalSliceSupport

namespace CollatzConjecture.Row314Axis40OriginalSliceClient

theorem original {b : ℕ} (addr : b % 2348273369088 = 1192762830610)
    (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (under : Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P b) :
    P b ↔ P (9*b-1) :=
  Row314Axis40OriginalSliceSupport.pay addr inv under

end CollatzConjecture.Row314Axis40OriginalSliceClient
