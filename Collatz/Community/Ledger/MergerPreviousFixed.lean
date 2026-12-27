import Collatz.Community.Ledger.Row314ResidualBuyerRank

/-! # A merging phase-82 helper is prepaid at its own size

For `c ≡ 82 (mod 576)` whose two arms meet (`T^i c = T^j (9c - 1)`):

* `cert`: `Row314PrepaidRank.Certificate old c` (the comparison at `c` holds outright);
* `previous_eq`: `previous c = c`;
* `previous_lt`: `previous c < previous B` for every phase-82 `B` with `c < B`;
* `external_lt`: `External.rank c < External.rank B` for such `B`;
* `supports`: `Supports previous c A` for every budget `A`.

Source and rank links of the template stay unproved.
-/

namespace CollatzConjecture.MergerPreviousFixed

open Function
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

theorem q_of_meet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {c i j : ℕ}
    (meet : shortcutStep^[i] c = shortcutStep^[j] (9 * c - 1)) : Q P c := by
  have label (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  exact (label i c).trans (meet ▸ (label j (9 * c - 1)).symm)

theorem cert {c i j : ℕ} (meet : shortcutStep^[i] c = shortcutStep^[j] (9 * c - 1)) :
    Row314PrepaidRank.Certificate old c := fun _ inv _ => q_of_meet inv meet

theorem floor {b : ℕ} (one : b % 576 = 82) : b ≤ old b :=
  Row314BatchMixedPrice.physical Extra one

theorem previous_eq {c i j : ℕ} (one : c % 576 = 82)
    (meet : shortcutStep^[i] c = shortcutStep^[j] (9 * c - 1)) : previous c = c :=
  Row314PrepaidRank.at_prepaid (floor one) (cert meet)

theorem previous_lt {B c i j : ℕ} (oneB : B % 576 = 82) (one : c % 576 = 82)
    (meet : shortcutStep^[i] c = shortcutStep^[j] (9 * c - 1)) (small : c < B) :
    previous c < previous B := by
  rw [previous_eq one meet]
  exact small.trans_le (Row314PrepaidRank.physical (floor oneB))

theorem external_lt {B c i j : ℕ} (oneB : B % 576 = 82) (one : c % 576 = 82)
    (meet : shortcutStep^[i] c = shortcutStep^[j] (9 * c - 1)) (small : c < B) :
    Row314ExternalBudget.rank c < Row314ExternalBudget.rank B := by
  rw [Row314ExternalBudget.at_height_one oneB, Row314ExternalBudget.at_height_one one]
  have := previous_lt oneB one meet small
  omega

theorem supports {c i j : ℕ} (meet : shortcutStep^[i] c = shortcutStep^[j] (9 * c - 1))
    (A : ℕ) : Row314CertifiedBudgetRank.Supports previous c A :=
  fun _ inv _ => q_of_meet inv meet

end CollatzConjecture.MergerPreviousFixed
