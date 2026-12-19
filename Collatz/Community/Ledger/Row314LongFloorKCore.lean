import Collatz.Community.Ledger.Row314RegisteredCarryCharts

namespace CollatzConjecture.Row314LongFloorK
open Row314DirectAffineCoupons (Form val cut valid grant stock)
open Row314RegisteredCarryCharts (buyer source)

abbrev start (v : ℕ) := 40296 + 65536*v
abbrev stride : ℕ := 65536*14348907

def Paid (v : ℕ) : Prop :=
  ∀ (k : ℕ) {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
    Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (start v + stride*k)) →
    ThreeLowPairRank.Q P (buyer (start v + stride*k))

theorem of_fee_one (v : ℕ) (d : Form) (h : ℕ) (cross : Bool)
    (wallet : ∀ n, stock (val d n) = val d n)
    (contact : valid (cut source (start v) stride) d 27 h 1 cross = true) : Paid v := by
  intro k P inv prior
  have available : ∀ j, stock (val d j) ≤ 1*val d j := fun j => by
    simpa only [Nat.one_mul] using (wallet j).le
  have support := grant available contact k
  rw [Row314DirectAffineCoupons.val_cut] at support
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*(start v+stride*k)) _ inv prior
  intro h j addr param
  have same : j = start v + stride*k := by omega
  subst j
  exact Row314RunOneSourceOriginalClient.funded_of_witness addr
    (Row314RunOneSourceOriginalClient.selected_stock _) support

#print axioms of_fee_one
end CollatzConjecture.Row314LongFloorK
