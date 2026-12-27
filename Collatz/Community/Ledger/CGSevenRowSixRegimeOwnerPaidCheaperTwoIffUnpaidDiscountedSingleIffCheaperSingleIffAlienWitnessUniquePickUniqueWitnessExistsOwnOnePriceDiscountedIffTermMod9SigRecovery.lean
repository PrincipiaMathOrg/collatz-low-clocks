import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery
import Collatz.Community.Ledger.CGWitnessQuotientUnique
import Collatz.Community.Ledger.CGWitnessPickUnique
import Collatz.Community.Ledger.CGSevenRowSixRegimeSplit
import Collatz.Community.Ledger.CGSevenRowIffFailure
import Collatz.Community.Ledger.CGSevenRowTerminal
import Collatz.Community.Ledger.CGSevenRowWitness

/-! Owner-Paid, cheaper, two-iff, unpaid-row,
Discounted, discounted single-iff, cheaper
single-iff, alien-witness-owner and
witness-owner-uniqueness,
pick-uniqueness, witness-owner-existence, OwnOne,
price-Discounted-iff, terminal-match and
c-mod-nine signature recovery for the six regimes of the conditional
discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing
`CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery`,
`CGWitnessQuotientUnique` and
`CGSevenRowSixRegimeSplit`.  On a seven-row
helper each of the six regimes is recovered from
its signature: location (collapsed or residual),
row-owner Paid status, strict price advantage
status, whether both single iff statements
together hold, unpaid-row status, Discounted
status, quotient uniqueness status, whether the
Discounted single iff statement holds, whether
the cheaper single iff statement holds, and
whether an alien witness owner exists, and
whether witness-owner uniqueness holds, and
whether pick uniqueness holds, and
whether a witness owner exists, and
whether OwnOne holds,
whether the strict price comparison holds iff
Discounted, and whether the matching row owner
is terminal for the helper, and whether
c % 9 = 1.  The six
signatures are distinct and cover every
possibility; the remaining signature combinations
are impossible, grouped as in the previous slice
together with: failure of OwnOne, failure of
the price-Discounted iff and failure of the
terminal match (every seven-row helper
satisfies OwnOne, the strict price comparison
holds iff Discounted, and the matching row
owner is terminal).  Whether quotient/witness-owner/pick
uniqueness holds, whether an unpaid-row, alien or
witness-owner witness is satisfiable, the necessity projection
over all 71 forms, and the unconditional full
two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTermMod9SigRecovery
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)
open CGTerminalWitnessUnique (WitnessOwnerUnique WitnessOwner)
open CGWitnessPickUnique (PickUnique)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualQuotientRegime ResidualAlienRegime)
open CGSevenRowSixRegimeSplit
  (ResidualUnpaidQuotientRegime
   ResidualUnpaidAlienRegime)

/-- CollapsedQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine signature. -/
theorem collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧
      RowOwnerPaid c w ∧
      ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ Discounted c ∧
      QuotientUnique c ∧
      (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      ¬ ((∃ h, AlienWitnessOwner h c w)) ∧
      WitnessOwnerUnique c ∧
      PickUnique c ∧
      ¬ ((∃ h, WitnessOwner h c)) ∧
      Row314OwnTwoLift.OwnOne c ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
          Discounted c) ∧
      ((∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hA t) c) ∨
        (∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hB t) c) ∨
        (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hC t) c) ∨
        (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hD t) c) ∨
        (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hE t) c) ∨
        (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hF t) c) ∨
        (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hG t) c)) ∧
      c % 9 = 1 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_signature_iff
        hit).1 h
    have hterm := CGSevenRowTerminal.terminal_of_sevenRow hit
    have hmod := CGSevenRowWitness.sevenRow_c_mod_nine hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hmod⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- CollapsedAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine signature. -/
theorem collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧
      RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      Discounted c ∧
      ¬ QuotientUnique c ∧
      ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      (∃ h, AlienWitnessOwner h c w) ∧
      ¬ WitnessOwnerUnique c ∧
      ¬ PickUnique c ∧
      (∃ h, WitnessOwner h c) ∧
      Row314OwnTwoLift.OwnOne c ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
          Discounted c) ∧
      ((∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hA t) c) ∨
        (∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hB t) c) ∨
        (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hC t) c) ∨
        (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hD t) c) ∨
        (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hE t) c) ∨
        (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hF t) c) ∨
        (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hG t) c)) ∧
      c % 9 = 1 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_signature_iff
        hit).1 h
    have hterm := CGSevenRowTerminal.terminal_of_sevenRow hit
    have hmod := CGSevenRowWitness.sevenRow_c_mod_nine hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hmod⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- ResidualUnpaidQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine signature. -/
theorem residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidQuotientRegime c w ↔
      ResidualRow c w ∧
      ¬ RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      CGWitnessSufficiency.UnpaidRow c w ∧
      Discounted c ∧
      QuotientUnique c ∧
      (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      ¬ ((∃ h, AlienWitnessOwner h c w)) ∧
      WitnessOwnerUnique c ∧
      PickUnique c ∧
      (∃ h, WitnessOwner h c) ∧
      Row314OwnTwoLift.OwnOne c ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
          Discounted c) ∧
      ((∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hA t) c) ∨
        (∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hB t) c) ∨
        (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hC t) c) ∨
        (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hD t) c) ∨
        (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hE t) c) ∨
        (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hF t) c) ∨
        (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hG t) c)) ∧
      c % 9 = 1 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_signature_iff
        hit).1 h
    have hterm := CGSevenRowTerminal.terminal_of_sevenRow hit
    have hmod := CGSevenRowWitness.sevenRow_c_mod_nine hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hmod⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- ResidualUnpaidAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine signature. -/
theorem residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidAlienRegime c w ↔
      ResidualRow c w ∧
      ¬ RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      CGWitnessSufficiency.UnpaidRow c w ∧
      Discounted c ∧
      ¬ QuotientUnique c ∧
      (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      (∃ h, AlienWitnessOwner h c w) ∧
      ¬ WitnessOwnerUnique c ∧
      ¬ PickUnique c ∧
      (∃ h, WitnessOwner h c) ∧
      Row314OwnTwoLift.OwnOne c ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
          Discounted c) ∧
      ((∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hA t) c) ∨
        (∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hB t) c) ∨
        (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hC t) c) ∨
        (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hD t) c) ∨
        (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hE t) c) ∨
        (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hF t) c) ∨
        (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hG t) c)) ∧
      c % 9 = 1 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_signature_iff
        hit).1 h
    have hterm := CGSevenRowTerminal.terminal_of_sevenRow hit
    have hmod := CGSevenRowWitness.sevenRow_c_mod_nine hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hmod⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- ResidualQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine signature. -/
theorem residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧
      RowOwnerPaid c w ∧
      ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ Discounted c ∧
      QuotientUnique c ∧
      (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      ¬ ((∃ h, AlienWitnessOwner h c w)) ∧
      WitnessOwnerUnique c ∧
      PickUnique c ∧
      ¬ ((∃ h, WitnessOwner h c)) ∧
      Row314OwnTwoLift.OwnOne c ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
          Discounted c) ∧
      ((∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hA t) c) ∨
        (∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hB t) c) ∨
        (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hC t) c) ∨
        (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hD t) c) ∨
        (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hE t) c) ∨
        (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hF t) c) ∨
        (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hG t) c)) ∧
      c % 9 = 1 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_signature_iff
        hit).1 h
    have hterm := CGSevenRowTerminal.terminal_of_sevenRow hit
    have hmod := CGSevenRowWitness.sevenRow_c_mod_nine hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hmod⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- ResidualAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine signature. -/
theorem residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧
      RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      Discounted c ∧
      ¬ QuotientUnique c ∧
      ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      (∃ h, AlienWitnessOwner h c w) ∧
      ¬ WitnessOwnerUnique c ∧
      ¬ PickUnique c ∧
      (∃ h, WitnessOwner h c) ∧
      Row314OwnTwoLift.OwnOne c ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
          Discounted c) ∧
      ((∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hA t) c) ∨
        (∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hB t) c) ∨
        (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hC t) c) ∨
        (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hD t) c) ∨
        (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hE t) c) ∨
        (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hF t) c) ∨
        (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hG t) c)) ∧
      c % 9 = 1 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_signature_iff
        hit).1 h
    have hterm := CGSevenRowTerminal.terminal_of_sevenRow hit
    have hmod := CGSevenRowWitness.sevenRow_c_mod_nine hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hmod⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- Collapsed with failure of row-owner Paid is
impossible. -/
theorem collapsed_not_ownerPaid_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧ ¬ RowOwnerPaid c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.collapsed_not_ownerPaid_terminalMatchSignature_impossible
    hit

/-- Row-owner Paid with an unpaid row is
impossible. -/
theorem ownerPaid_unpaid_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.ownerPaid_unpaid_terminalMatchSignature_impossible
    hit

/-- Failure of row-owner Paid with no unpaid row
is impossible. -/
theorem not_ownerPaid_not_unpaid_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_ownerPaid_not_unpaid_terminalMatchSignature_impossible
    hit

/-- Failure of row-owner Paid with no strict price
advantage is impossible. -/
theorem not_ownerPaid_not_cheaper_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_ownerPaid_not_cheaper_terminalMatchSignature_impossible
    hit

/-- Failure of row-owner Paid with failure of the
two iff statements together is impossible. -/
theorem not_ownerPaid_not_twoIff_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_ownerPaid_not_twoIff_terminalMatchSignature_impossible
    hit

/-- No strict price advantage without quotient
uniqueness is impossible. -/
theorem not_cheaper_not_quotient_cModNineSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_cheaper_not_quotient_terminalMatchSignature_impossible
    hit

/-- Failure of the two iff statements together
with quotient uniqueness is impossible. -/
theorem not_twoIff_quotient_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_twoIff_quotient_terminalMatchSignature_impossible
    hit

/-- Row-owner Paid with both a strict price
advantage and the two iff statements together
is impossible. -/
theorem ownerPaid_cheaper_twoIff_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.ownerPaid_cheaper_twoIff_terminalMatchSignature_impossible
    hit

/-- Discounted with no strict price advantage is
impossible. -/
theorem discounted_not_cheaper_cModNineSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (Discounted c ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.discounted_not_cheaper_terminalMatchSignature_impossible
    hit

/-- Failure of Discounted with a strict price
advantage is impossible. -/
theorem not_discounted_cheaper_cModNineSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ Discounted c ∧ weight c < weight (CGRowArithmetic.buyer w)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_discounted_cheaper_terminalMatchSignature_impossible
    hit

/-- The Discounted single iff with neither quotient
uniqueness nor an unpaid row is impossible. -/
theorem singleIff_not_quotient_not_unpaid_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.singleIff_not_quotient_not_unpaid_terminalMatchSignature_impossible
    hit

/-- Failure of the Discounted single iff with
quotient uniqueness is impossible. -/
theorem not_singleIff_quotient_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_singleIff_quotient_terminalMatchSignature_impossible
    hit

/-- Failure of the Discounted single iff with an
unpaid row is impossible. -/
theorem not_singleIff_unpaid_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_singleIff_unpaid_terminalMatchSignature_impossible
    hit

/-- The cheaper single iff with neither quotient
uniqueness nor an unpaid row is impossible. -/
theorem cheaperSingleIff_not_quotient_not_unpaid_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.cheaperSingleIff_not_quotient_not_unpaid_terminalMatchSignature_impossible
    hit

/-- Failure of the cheaper single iff with
quotient uniqueness is impossible. -/
theorem not_cheaperSingleIff_quotient_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_cheaperSingleIff_quotient_terminalMatchSignature_impossible
    hit

/-- Failure of the cheaper single iff with an
unpaid row is impossible. -/
theorem not_cheaperSingleIff_unpaid_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_cheaperSingleIff_unpaid_terminalMatchSignature_impossible
    hit

/-- An alien witness owner with quotient
uniqueness is impossible. -/
theorem alien_quotient_cModNineSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((∃ h, AlienWitnessOwner h c w) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.alien_quotient_terminalMatchSignature_impossible
    hit

/-- No alien witness owner without quotient
uniqueness is impossible. -/
theorem not_alien_not_quotient_cModNineSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (∃ h, AlienWitnessOwner h c w) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_alien_not_quotient_terminalMatchSignature_impossible
    hit

/-- Witness-owner uniqueness without quotient
uniqueness is impossible. -/
theorem witnessUnique_not_quotient_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (WitnessOwnerUnique c ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.witnessUnique_not_quotient_terminalMatchSignature_impossible
    hit

/-- Failure of witness-owner uniqueness with
quotient uniqueness is impossible. -/
theorem not_witnessUnique_quotient_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ WitnessOwnerUnique c ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_witnessUnique_quotient_terminalMatchSignature_impossible
    hit

/-- Pick uniqueness without witness-owner
uniqueness is impossible. -/
theorem pickUnique_not_witnessUnique_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (PickUnique c ∧ ¬ WitnessOwnerUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.pickUnique_not_witnessUnique_terminalMatchSignature_impossible
    hit

/-- Failure of pick uniqueness with witness-owner
uniqueness is impossible. -/
theorem not_pickUnique_witnessUnique_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ PickUnique c ∧ WitnessOwnerUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_pickUnique_witnessUnique_terminalMatchSignature_impossible
    hit

/-- Witness-owner existence without Discounted is
impossible. -/
theorem witnessExists_not_discounted_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((∃ h, WitnessOwner h c) ∧ ¬ Discounted c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.witnessExists_not_discounted_terminalMatchSignature_impossible
    hit

/-- Failure of witness-owner existence with
Discounted is impossible. -/
theorem not_witnessExists_discounted_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (∃ h, WitnessOwner h c) ∧ Discounted c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_witnessExists_discounted_terminalMatchSignature_impossible
    hit

/-- Failure of OwnOne on a seven-row helper is
impossible. -/
theorem not_ownOne_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ Row314OwnTwoLift.OwnOne c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_ownOne_terminalMatchSignature_impossible
    hit

/-- Failure of the price-Discounted iff on a
seven-row helper is impossible. -/
theorem not_priceDiscountedIff_terminalMatchSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
        Discounted c)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTerminalSigRecovery.not_priceDiscountedIff_terminalMatchSignature_impossible
    hit

/-- Failure of the terminal match on a seven-row
helper is impossible. -/
theorem not_terminalMatch_cModNineSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ ((∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hA t) c) ∨
        (∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hB t) c) ∨
        (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hC t) c) ∨
        (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hD t) c) ∨
        (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hE t) c) ∨
        (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hF t) c) ∨
        (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hG t) c))) := by
  intro hnot
  exact hnot
    (CGSevenRowTerminal.terminal_of_sevenRow hit)

/-- Failure of c % 9 = 1 on a seven-row helper is
impossible. -/
theorem not_cModNine_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 9 = 1) := by
  intro hnot
  exact hnot
    (CGSevenRowWitness.sevenRow_c_mod_nine hit)

/-- The six owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien witness-uniqueness pick-uniqueness witness-owner-existence OwnOne price-Discounted-iff terminal-match
signatures cover every seven-row helper. -/
theorem ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧
        RowOwnerPaid c w ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ Discounted c ∧
        QuotientUnique c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ ((∃ h, AlienWitnessOwner h c w)) ∧
        WitnessOwnerUnique c ∧
        PickUnique c ∧
        ¬ ((∃ h, WitnessOwner h c)) ∧
        Row314OwnTwoLift.OwnOne c ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          Discounted c) ∧
        ((∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hA t) c) ∨
        (∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hB t) c) ∨
        (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hC t) c) ∨
        (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hD t) c) ∨
        (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hE t) c) ∨
        (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hF t) c) ∨
        (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hG t) c)) ∧
        c % 9 = 1) ∨
    (CollapsedClass c w ∧
        RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c ∧
        ¬ QuotientUnique c ∧
        ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        (∃ h, AlienWitnessOwner h c w) ∧
        ¬ WitnessOwnerUnique c ∧
        ¬ PickUnique c ∧
        (∃ h, WitnessOwner h c) ∧
        Row314OwnTwoLift.OwnOne c ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          Discounted c) ∧
        ((∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hA t) c) ∨
        (∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hB t) c) ∨
        (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hC t) c) ∨
        (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hD t) c) ∨
        (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hE t) c) ∨
        (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hF t) c) ∨
        (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hG t) c)) ∧
        c % 9 = 1) ∨
    (ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c ∧
        QuotientUnique c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ ((∃ h, AlienWitnessOwner h c w)) ∧
        WitnessOwnerUnique c ∧
        PickUnique c ∧
        (∃ h, WitnessOwner h c) ∧
        Row314OwnTwoLift.OwnOne c ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          Discounted c) ∧
        ((∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hA t) c) ∨
        (∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hB t) c) ∨
        (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hC t) c) ∨
        (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hD t) c) ∨
        (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hE t) c) ∨
        (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hF t) c) ∨
        (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hG t) c)) ∧
        c % 9 = 1) ∨
    (ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c ∧
        ¬ QuotientUnique c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (∃ h, AlienWitnessOwner h c w) ∧
        ¬ WitnessOwnerUnique c ∧
        ¬ PickUnique c ∧
        (∃ h, WitnessOwner h c) ∧
        Row314OwnTwoLift.OwnOne c ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          Discounted c) ∧
        ((∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hA t) c) ∨
        (∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hB t) c) ∨
        (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hC t) c) ∨
        (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hD t) c) ∨
        (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hE t) c) ∨
        (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hF t) c) ∨
        (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hG t) c)) ∧
        c % 9 = 1) ∨
    (ResidualRow c w ∧
        RowOwnerPaid c w ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ Discounted c ∧
        QuotientUnique c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ ((∃ h, AlienWitnessOwner h c w)) ∧
        WitnessOwnerUnique c ∧
        PickUnique c ∧
        ¬ ((∃ h, WitnessOwner h c)) ∧
        Row314OwnTwoLift.OwnOne c ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          Discounted c) ∧
        ((∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hA t) c) ∨
        (∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hB t) c) ∨
        (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hC t) c) ∨
        (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hD t) c) ∨
        (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hE t) c) ∨
        (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hF t) c) ∨
        (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hG t) c)) ∧
        c % 9 = 1) ∨
    (ResidualRow c w ∧
        RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c ∧
        ¬ QuotientUnique c ∧
        ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        (∃ h, AlienWitnessOwner h c w) ∧
        ¬ WitnessOwnerUnique c ∧
        ¬ PickUnique c ∧
        (∃ h, WitnessOwner h c) ∧
        Row314OwnTwoLift.OwnOne c ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          Discounted c) ∧
        ((∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hA t) c) ∨
        (∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t ∧
          Row314CostedPointed.terminal (ABWholeClassMergers.hB t) c) ∨
        (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hC t) c) ∨
        (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hD t) c) ∨
        (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hE t) c) ∨
        (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hF t) c) ∨
        (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
          Row314CostedPointed.terminal (CGWholeClassMergers.hG t) c)) ∧
        c % 9 = 1) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
        hit).1 h.1)))))

#print axioms collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
#print axioms collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
#print axioms residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
#print axioms residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
#print axioms residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
#print axioms residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_iff
#print axioms collapsed_not_ownerPaid_terminalMatchSignature_impossible
#print axioms ownerPaid_unpaid_terminalMatchSignature_impossible
#print axioms not_ownerPaid_not_unpaid_terminalMatchSignature_impossible
#print axioms not_ownerPaid_not_cheaper_terminalMatchSignature_impossible
#print axioms not_ownerPaid_not_twoIff_terminalMatchSignature_impossible
#print axioms not_cheaper_not_quotient_cModNineSignature_impossible
#print axioms not_twoIff_quotient_terminalMatchSignature_impossible
#print axioms ownerPaid_cheaper_twoIff_terminalMatchSignature_impossible
#print axioms discounted_not_cheaper_cModNineSignature_impossible
#print axioms not_discounted_cheaper_cModNineSignature_impossible
#print axioms singleIff_not_quotient_not_unpaid_terminalMatchSignature_impossible
#print axioms not_singleIff_quotient_terminalMatchSignature_impossible
#print axioms not_singleIff_unpaid_terminalMatchSignature_impossible
#print axioms cheaperSingleIff_not_quotient_not_unpaid_terminalMatchSignature_impossible
#print axioms not_cheaperSingleIff_quotient_terminalMatchSignature_impossible
#print axioms not_cheaperSingleIff_unpaid_terminalMatchSignature_impossible
#print axioms alien_quotient_cModNineSignature_impossible
#print axioms not_alien_not_quotient_cModNineSignature_impossible
#print axioms witnessUnique_not_quotient_terminalMatchSignature_impossible
#print axioms not_witnessUnique_quotient_terminalMatchSignature_impossible
#print axioms pickUnique_not_witnessUnique_terminalMatchSignature_impossible
#print axioms not_pickUnique_witnessUnique_terminalMatchSignature_impossible
#print axioms witnessExists_not_discounted_terminalMatchSignature_impossible
#print axioms not_witnessExists_discounted_terminalMatchSignature_impossible
#print axioms not_ownOne_terminalMatchSignature_impossible
#print axioms not_priceDiscountedIff_terminalMatchSignature_impossible
#print axioms not_terminalMatch_cModNineSignature_impossible
#print axioms not_cModNine_impossible
#print axioms ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTermMod9SigRecovery
