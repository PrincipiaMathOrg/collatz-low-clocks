import Collatz.Community.Ledger.Row314B08GateFourGraphOriginal
import Collatz.Community.Ledger.Row314B08GateFourInterior

namespace CollatzConjecture.Row314B08GateFourOriginalBuyer

open Axis36OddGate (Agree B Helpers)
open Axis36ReturnPrice (buyer Matching)
open Row314B08GateFourInterior (row)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314CostedPointed (K)

theorem exclusion : Row314B08GateFourInterior.BuyerExclusion :=
  Row314B08GateFourGraph.unmarked

theorem exact_price32 (j : ℕ) :
    Row314CrossedFloorBatchCriterion.weight (B (3 + 32*j)) = K * 2^30 * B (3 + 32*j) :=
  Row314B08GateFourInterior.exact_price32 exclusion j

theorem helpers35 {P : ℕ → Prop} (v : ℕ) (below : Below old P (buyer v)) :
    Helpers P (35 + 64*v) :=
  Row314B08GateFourInterior.helpers35 exclusion v below

theorem nine {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {t : ℕ} (lane : Axis36ShortReturn.Lane t) (below : Below old P (B (Axis36ShortReturn.gate t))) :
    Agree P (B (Axis36ShortReturn.gate t)) :=
  Row314B08GateFourInterior.nine exclusion inv lane below

theorem direct {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {v c : ℕ} (matchAt : Matching v c) (phase : c % 576 = 82) (small : c < buyer v)
    (reg : Row314RepriceLower.DirectImages c) (below : Below old P (buyer v)) : Agree P (buyer v) :=
  Row314B08GateFourInterior.direct exclusion inv matchAt phase small reg below

/-- The original buyer on v = 2033897 + 33554432*k, with the graph comparison supplied. -/
theorem original (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer (row k))) : Agree P (buyer (row k)) :=
  Row314B08GateFourInterior.interior_original exclusion k inv below

#print axioms exclusion
#print axioms exact_price32
#print axioms helpers35
#print axioms nine
#print axioms direct
#print axioms original

end CollatzConjecture.Row314B08GateFourOriginalBuyer
