import Collatz.Community.Ledger.Row314Raw53OrdinaryBuyerCharts

namespace CollatzConjecture.Row314VolunteerProjectionP1
open Row314RegisteredCarryCharts (buyer)
open Row314Raw53OrdinaryBuyerCharts (certified)

/-- Chat 8's V3 word has 113 odd ticks on the lower rail and 111 on the upper. -/
theorem physical : certified 302440 (2^183) 203 = true := by decide +kernel

/-- Common coordinate used by all 37 signed rows. -/
theorem parameter (k : ℕ) :
    40296+65536*(4+2^167*k) = 302440+2^183*k := by omega

theorem original (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ThreeLowPairRank.Q P (buyer (40296+65536*(4+2^167*k))) := by
  rw [parameter]
  exact Row314Raw53OrdinaryBuyerCharts.original physical k inv

#print axioms physical
#print axioms parameter
#print axioms original
end CollatzConjecture.Row314VolunteerProjectionP1
