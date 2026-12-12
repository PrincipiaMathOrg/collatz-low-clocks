import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Row314BuyerCrossedShield

namespace CollatzConjecture.Row314MiddleCrossedFrontier

open Row314TwoFamilyIndependentFootprints (Shield Checked)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- Both height callbacks, with the already funded crossed comparisons removed
at the unchanged MiddleFootprints weight. -/
abbrev Remaining (L : ℕ) (P : ℕ → Prop) :=
  Row314CrossedCallbackReduction.SparseCallbackNotSwapped
    (Row314MiddleFootprints.weight L) Shield Row314MiddleFootprints.Kept
    Row314CompSixCuts.Six Checked P

theorem remaining_iff_not_swapped (L : ℕ) :
    Row314MiddleFootprints.Remaining L ReachesOne ↔ Remaining L ReachesOne :=
  Row314CrossedCallbackReduction.sparse_iff_not_swapped invariant
    (Row314MiddleFootprints.weight L) Shield Row314MiddleFootprints.Kept
    Row314CompSixCuts.Six Checked

theorem open_steps_iff_not_swapped {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans (remaining_iff_not_swapped L)

theorem collatz_iff_not_swapped {L : ℕ} (big : 2 ^ 77 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ Remaining L ReachesOne :=
  (Row314MiddleFootprints.collatz_iff_remaining big).trans (remaining_iff_not_swapped L)

/-- A crossed cell whose helper is actually in the common Shield gives a
certificate at MiddleFootprints as well as at the Buyer frontier. -/
theorem swapped_of_bought (L : ℕ) {h : ℕ} (hit : Row314BuyerCrossedShield.BoughtE h) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (82 + 288 * h) :=
  Row314BuyerCrossedShield.swapped_of_bought Row314MiddleFootprints.Allowed L
    (Row314TariffBottom.ceiling Row314FootRank.high) hit

#print axioms open_steps_iff_not_swapped
#print axioms collatz_iff_not_swapped
#print axioms swapped_of_bought

end CollatzConjecture.Row314MiddleCrossedFrontier
