import Collatz.Community.Ledger.TowerPurchaseRows0
import Collatz.Community.Ledger.TowerPurchaseRows1
import Collatz.Community.Ledger.TowerPurchaseRows2
import Collatz.Community.Ledger.TowerPurchaseRows3
import Collatz.Community.Ledger.TowerPurchaseRows4

/-! # Tower purchase table (lean-0ec4e2826136)

All 933 paper rows (544 with stripped pair `{x, 3x+2}`, 389 with `{x, 9x+8}`), each kernel-checked
by `TowerPurchaseCore.rowOK`. At every live source `sA + sS t` and under the original Below at the
largest gate `B t = Ba + Bs t`, the largest purchase `Q P (B t)` is equivalent to the tower
comparison `P (c - 1) ↔ P (m c - 1)` with `c = za + zs t + 1`, `m ∈ {3, 9}`.
A reduction only: no comparison is proved. -/

namespace CollatzConjecture.TowerPurchaseTable
open TowerPurchaseCore

def rows : List Row :=
  TowerPurchaseRows0.rows ++ TowerPurchaseRows1.rows ++ TowerPurchaseRows2.rows ++
    TowerPurchaseRows3.rows ++ TowerPurchaseRows4.rows

theorem rows_ok : rows.all rowOK = true := by
  simp only [rows, List.all_append, TowerPurchaseRows0.rows_ok, TowerPurchaseRows1.rows_ok,
    TowerPurchaseRows2.rows_ok, TowerPurchaseRows3.rows_ok, TowerPurchaseRows4.rows_ok,
    Bool.and_self]

theorem tower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ e ∈ rows, ∀ t, Live (e.sA + e.sS * t) →
      TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (e.Ba + e.Bs * t) →
      (TriplingOneFamilySparseRequests.Q P (e.Ba + e.Bs * t) ↔
        (P ((e.za + e.zs * t + 1) - 1) ↔ P (e.m * (e.za + e.zs * t + 1) - 1))) :=
  fun e he t lv below => row_sound hp (List.all_eq_true.mp rows_ok e he) t lv below

#print axioms tower
end CollatzConjecture.TowerPurchaseTable
