import Collatz.Community.Ledger.Row314BuyerFootprints
import Collatz.Community.Ledger.Row314BuyerCrossedShield

namespace CollatzConjecture.Row314BuyerBought

open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

private theorem remaining_iff_bought (L : ℕ) :
    Row314BuyerFootprints.Remaining L ReachesOne ↔
      Row314BuyerCrossedShield.SparseCallbackBoughtE
        (Row314BuyerFootprints.weight L) Row314TwoFamilyIndependentFootprints.Shield
        (Row314BuyerFootprints.Kept L) Row314CompSixCuts.Six
        Row314TwoFamilyIndependentFootprints.Checked ReachesOne :=
  Row314BuyerCrossedShield.sparse_iff_bought invariant
    (ThreeRow314Price.weight L
      (Row314MiddleRaise.price (Row314BuyerFootprints.Allowed L))
      (Row314TariffBottom.ceiling Row314FootRank.high))
    _ _ _ _ (fun _ hb => Row314BuyerCrossedShield.swapped_of_bought _ L _ hb)

theorem open_steps_iff_bought {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314BuyerCrossedShield.SparseCallbackBoughtE
        (Row314BuyerFootprints.weight L) Row314TwoFamilyIndependentFootprints.Shield
        (Row314BuyerFootprints.Kept L) Row314CompSixCuts.Six
        Row314TwoFamilyIndependentFootprints.Checked ReachesOne :=
  (Row314BuyerFootprints.open_steps_iff_remaining big).trans (remaining_iff_bought L)

theorem collatz_iff_bought {L : ℕ} (big : 2 ^ 77 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
      Row314BuyerCrossedShield.SparseCallbackBoughtE
        (Row314BuyerFootprints.weight L) Row314TwoFamilyIndependentFootprints.Shield
        (Row314BuyerFootprints.Kept L) Row314CompSixCuts.Six
        Row314TwoFamilyIndependentFootprints.Checked ReachesOne :=
  (Row314BuyerFootprints.collatz_iff_remaining big).trans (remaining_iff_bought L)

#print axioms open_steps_iff_bought
#print axioms collatz_iff_bought

end CollatzConjecture.Row314BuyerBought
