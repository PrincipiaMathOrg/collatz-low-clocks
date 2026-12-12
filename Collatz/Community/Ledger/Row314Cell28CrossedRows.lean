import Collatz.Community.Ledger.Row314Cell28CrossedTower
import Collatz.Community.Ledger.Cell28FloorPaidRaise
/-!
# Cell 28: the exchanged tower and all 29 certified table rows, cut together

`Cell28FloorPaidRaise.middle_all` (@mali, table by @kelvinleung) buys Q(B) on every row of
`Cell28FloorTable.row` at every `Row314MiddleRaise.weight E L`; for the 19 crossed rows this is
not a `Row314CommonRank.Paid` disjunct, so those callers were still in
`Row314MiddleFootprints.Remaining`. Here they are cut together with the exchanged tower
`Row314Cell28CrossedTower.Cut` (clock 61 + 2j, every j).
-/
namespace CollatzConjecture.Row314Cell28CrossedRows
open Row314TariffBottom (parent Goal)
open Row314Cell28CrossedTower (index parent_index Cut cut_pay)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- Indices of the callers B 4 (start + step v) of the 29 certified cell-28 table rows. -/
def RowCut (h : ℕ) : Prop :=
  ∃ i : Fin 29, ∃ v, h=index ((Cell28FloorTable.row i).start+(Cell28FloorTable.row i).step*v)

theorem row_pay {U P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (hit : RowCut h) : Goal (Row314MiddleRaise.weight U L) P h := by
  obtain ⟨i,v,rfl⟩ := hit
  intro below
  rw [parent_index] at below ⊢
  exact Cell28FloorPaidRaise.middle_all U i L v inv below

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield Row314MiddleFootprints.Kept h →
    h%32768≠20871 → ¬Row314CompSixCuts.Six h →
    ¬Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h →
    ¬Row314TwoFamilyIndependentFootprints.Checked h → ¬Cut h → ¬RowCut h →
    Goal (Row314MiddleFootprints.weight L) P h

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne := by
  rw [Row314Cell28CrossedTower.middle_open_steps_iff_remaining big]
  constructor
  · intro old h a b c d e f _
    exact old h a b c d e f
  intro next h a b c d e f
  by_cases hit : RowCut h
  · exact row_pay invariant hit
  exact next h a b c d e f hit

#print axioms row_pay
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314Cell28CrossedRows
