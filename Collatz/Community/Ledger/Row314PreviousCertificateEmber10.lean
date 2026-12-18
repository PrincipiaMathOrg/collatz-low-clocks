import Collatz.Community.Ledger.Row314ExternalBudget
import Collatz.Community.Ledger.Row314PrepaidRank

/-!
# Previous-rank equality iff prepaid certificate, under a strict floor

`previous` is the prepaid rank `Row314PrepaidRank.weight old` over
`old = Row314CrossedFloorBatchCriterion.weight`
(`Row314ExternalBudget.previous`, `Row314PrepaidFrontier.rank`).
`weight W d = d` when `d ≤ W d ∧ Certificate W d`, and `weight W d = W d`
otherwise. Hence under the strict floor `d < old d`:

- `previous d = d` iff `Certificate old d` (`previous_eq_iff`): the
  forward direction is `Row314PrepaidRank.at_prepaid`; the reverse needs
  the strict floor, since at `old d = d` without a certificate the
  weight is still `d` through the old branch.
- A certificate turns old-rank `Below` data at `d` into `Q P d`
  (`q_of_below_of_certificate`), matching the source note's
  "Settled Q(d) from Below(d)".
- A certificate plus both floors turns a physical `d < b` into a strict
  previous-rank descent (`previous_descent_of_certificate`, the landed
  `Row314PrepaidRank.purchase`).

Not addressed: the W303 weight-ratio dichotomy (`> 2^735`, source note
n-7f84b471e2), the `Supports previous d (previous b)` obligation, and
the `B % 576 = 370` buyer-guard budget name. No landed statements for
these were located; the note itself records the budget name as needed.
-/

namespace CollatzConjecture.Row314PreviousCertificateEmber10

theorem previous_eq_of_certificate {d : ℕ}
    (floor : d ≤ Row314PrepaidFrontier.old d)
    (cert : Row314PrepaidRank.Certificate Row314PrepaidFrontier.old d) :
    Row314ExternalBudget.previous d = d :=
  Row314PrepaidRank.at_prepaid floor cert

theorem certificate_of_previous_eq {d : ℕ}
    (lt : d < Row314PrepaidFrontier.old d)
    (eq : Row314ExternalBudget.previous d = d) :
    Row314PrepaidRank.Certificate Row314PrepaidFrontier.old d := by
  change Row314PrepaidRank.weight Row314PrepaidFrontier.old d = d at eq
  unfold Row314PrepaidRank.weight at eq
  split_ifs at eq with h
  · exact h.2
  · exact absurd eq (ne_of_gt lt)

theorem previous_eq_iff {d : ℕ} (lt : d < Row314PrepaidFrontier.old d) :
    Row314ExternalBudget.previous d = d ↔
      Row314PrepaidRank.Certificate Row314PrepaidFrontier.old d :=
  ⟨certificate_of_previous_eq lt,
    fun cert => previous_eq_of_certificate lt.le cert⟩

theorem q_of_below_of_certificate {P : ℕ → Prop} {d : ℕ}
    (floor : d ≤ Row314PrepaidFrontier.old d)
    (cert : Row314PrepaidRank.Certificate Row314PrepaidFrontier.old d)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314PrepaidFrontier.old P d) :
    ThreeLowPairRank.Q P d :=
  cert P inv (fun c cp cu fit => below c cp cu (fit.trans_le floor))

theorem previous_descent_of_certificate {d b : ℕ}
    (floorD : d ≤ Row314PrepaidFrontier.old d)
    (floorB : b ≤ Row314PrepaidFrontier.old b)
    (cert : Row314PrepaidRank.Certificate Row314PrepaidFrontier.old d)
    (small : d < b) :
    Row314ExternalBudget.previous d < Row314ExternalBudget.previous b :=
  Row314PrepaidRank.purchase floorD floorB cert small

end CollatzConjecture.Row314PreviousCertificateEmber10
