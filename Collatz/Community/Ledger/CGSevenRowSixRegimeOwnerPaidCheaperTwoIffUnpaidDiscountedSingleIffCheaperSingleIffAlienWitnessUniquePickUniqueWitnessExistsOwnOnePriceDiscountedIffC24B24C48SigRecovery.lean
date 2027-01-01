import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery
import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC12B12C24SigRecovery
import Collatz.Community.Ledger.CGWitnessQuotientUnique
import Collatz.Community.Ledger.CGWitnessPickUnique
import Collatz.Community.Ledger.CGSevenRowSixRegimeSplit
import Collatz.Community.Ledger.CGSevenRowIffFailure
import Collatz.Community.Ledger.CGSevenRowTerminal
import Collatz.Community.Ledger.CGSevenRowWitness
import Collatz.Community.Ledger.CGSixRowPriceIff
import Collatz.Community.Ledger.CGRowArithmetic

/-! Owner-Paid, cheaper, two-iff, unpaid-row,
Discounted, discounted single-iff, cheaper
single-iff, alien-witness-owner and
witness-owner-uniqueness,
pick-uniqueness, witness-owner-existence, OwnOne,
price-Discounted-iff, terminal-match,
c-mod-nine, w-mod-6561, c-mod-576, buyer-window, buyer-mod-576, c-mod-64, buyer-mod-64, c-mod-32, buyer-mod-32, c-mod-16, buyer-mod-16, c-mod-8, buyer-mod-8, c-mod-4, buyer-mod-4, c-mod-2, buyer-mod-2, c-mod-3, buyer-mod-3, c-mod-6, buyer-mod-6, c-mod-12, buyer-mod-12, c-mod-24, buyer-mod-24 and c-mod-48 signature recovery for the six regimes of the conditional
discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing
`CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery`,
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
is terminal for the helper, whether
c % 9 = 1, whether w % 6561 is one of
the seven row residues 3860, 4638, 3504,
6310, 6395, 2021, 3427, and whether
c % 576 = 82, whether the buyer window
buyer w < c < 2 ^ 30 * buyer w holds, and
whether buyer w % 576 = 82, whether c % 64 = 18, whether buyer w % 64 = 18, whether c % 32 = 18, whether buyer w % 32 = 18, whether c % 16 = 2, whether buyer w % 16 = 2, whether c % 8 = 2, and whether buyer w % 8 = 2, whether c % 4 = 2, whether buyer w % 4 = 2, whether c % 2 = 0, whether buyer w % 2 = 0, whether c % 3 = 1, whether buyer w % 3 = 1, whether c % 6 = 4, whether buyer w % 6 = 4, whether c % 12 = 10, whether buyer w % 12 = 10, whether c % 24 = 10, whether buyer w % 24 = 10, and whether c % 48 = 34.  The six
signatures are distinct and cover every
possibility; the remaining signature combinations
are impossible, grouped as in the previous slice
together with: failure of OwnOne, failure of
the price-Discounted iff, failure of the
terminal match, failure of c % 9 = 1,
failure of the w % 6561 residue condition,
failure of c % 576 = 82, failure of the
buyer window, failure of buyer w % 576 = 82, failure of c % 64 = 18, failure of buyer w % 64 = 18, failure of c % 32 = 18, failure of buyer w % 32 = 18 and failure of c % 16 = 2, failure of buyer w % 16 = 2, failure of c % 8 = 2, failure of buyer w % 8 = 2, failure of c % 4 = 2, failure of buyer w % 4 = 2, failure of c % 2 = 0, failure of buyer w % 2 = 0, failure of c % 3 = 1, failure of buyer w % 3 = 1, failure of c % 6 = 4, failure of buyer w % 6 = 4, failure of c % 12 = 10, failure of buyer w % 12 = 10, failure of c % 24 = 10, failure of buyer w % 24 = 10, failure of c % 48 = 34
(every seven-row helper satisfies OwnOne, the
strict price comparison holds iff Discounted,
the matching row owner is terminal, c % 9 = 1,
w % 6561 is a seven-row residue, and
c % 576 = 82, buyer w < c < 2 ^ 30 * buyer w,
buyer w % 576 = 82, c % 64 = 18, buyer w % 64 = 18, c % 32 = 18, buyer w % 32 = 18, c % 16 = 2, buyer w % 16 = 2, c % 8 = 2, buyer w % 8 = 2, c % 4 = 2, buyer w % 4 = 2, c % 2 = 0, buyer w % 2 = 0, c % 3 = 1, buyer w % 3 = 1, c % 6 = 4, buyer w % 6 = 4, c % 12 = 10, buyer w % 12 = 10, c % 24 = 10, buyer w % 24 = 10, and c % 48 = 34).  Whether quotient/witness-owner/pick
uniqueness holds, whether an unpaid-row, alien or
witness-owner witness is satisfiable, the necessity projection
over all 71 forms, and the unconditional full
two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24C48SigRecovery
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

/-- Seven-row helpers satisfy
`c % 48 = 34`, from `c % 576 = 82`. -/
theorem sevenRow_c_mod_48 {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) :
    c % 48 = 34 := by
  have h := CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTMod9C576SigRecovery.sevenRow_c_mod_576 hit
  omega

/-- CollapsedQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine w-mod-6561 c-mod-576 buyer-window buyer-mod-576 c-mod-64 buyer-mod-64 c-mod-32 buyer-mod-32 c-mod-16 buyer-mod-16 c-mod-8 buyer-mod-8 c-mod-4 buyer-mod-4 c-mod-2 buyer-mod-2 c-mod-3 buyer-mod-3 c-mod-6 buyer-mod-6 c-mod-12 buyer-mod-12 c-mod-24 buyer-mod-24 c-mod-48 signature. -/
theorem collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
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
      c % 9 = 1 ∧
      (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427) ∧
      c % 576 = 82 ∧
      (CGRowArithmetic.buyer w < c ∧
          c < 2 ^ 30 * CGRowArithmetic.buyer w) ∧
      CGRowArithmetic.buyer w % 576 = 82 ∧
      c % 64 = 18 ∧
      CGRowArithmetic.buyer w % 64 = 18 ∧
      c % 32 = 18 ∧
      CGRowArithmetic.buyer w % 32 = 18 ∧
      c % 16 = 2 ∧
      CGRowArithmetic.buyer w % 16 = 2 ∧
      c % 8 = 2 ∧
      CGRowArithmetic.buyer w % 8 = 2 ∧
      c % 4 = 2 ∧
      CGRowArithmetic.buyer w % 4 = 2 ∧
      c % 2 = 0 ∧
      CGRowArithmetic.buyer w % 2 = 0 ∧
      c % 3 = 1 ∧
      CGRowArithmetic.buyer w % 3 = 1 ∧
      c % 6 = 4 ∧
      CGRowArithmetic.buyer w % 6 = 4 ∧
      c % 12 = 10 ∧
      CGRowArithmetic.buyer w % 12 = 10 ∧
      c % 24 = 10 ∧
      CGRowArithmetic.buyer w % 24 = 10 ∧
      c % 48 = 34 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_signature_iff
        hit).1 h
    have hc48 := sevenRow_c_mod_48 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc48⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41⟩

/-- CollapsedAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine w-mod-6561 c-mod-576 buyer-window buyer-mod-576 c-mod-64 buyer-mod-64 c-mod-32 buyer-mod-32 c-mod-16 buyer-mod-16 c-mod-8 buyer-mod-8 c-mod-4 buyer-mod-4 c-mod-2 buyer-mod-2 c-mod-3 buyer-mod-3 c-mod-6 buyer-mod-6 c-mod-12 buyer-mod-12 c-mod-24 buyer-mod-24 c-mod-48 signature. -/
theorem collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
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
      c % 9 = 1 ∧
      (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427) ∧
      c % 576 = 82 ∧
      (CGRowArithmetic.buyer w < c ∧
          c < 2 ^ 30 * CGRowArithmetic.buyer w) ∧
      CGRowArithmetic.buyer w % 576 = 82 ∧
      c % 64 = 18 ∧
      CGRowArithmetic.buyer w % 64 = 18 ∧
      c % 32 = 18 ∧
      CGRowArithmetic.buyer w % 32 = 18 ∧
      c % 16 = 2 ∧
      CGRowArithmetic.buyer w % 16 = 2 ∧
      c % 8 = 2 ∧
      CGRowArithmetic.buyer w % 8 = 2 ∧
      c % 4 = 2 ∧
      CGRowArithmetic.buyer w % 4 = 2 ∧
      c % 2 = 0 ∧
      CGRowArithmetic.buyer w % 2 = 0 ∧
      c % 3 = 1 ∧
      CGRowArithmetic.buyer w % 3 = 1 ∧
      c % 6 = 4 ∧
      CGRowArithmetic.buyer w % 6 = 4 ∧
      c % 12 = 10 ∧
      CGRowArithmetic.buyer w % 12 = 10 ∧
      c % 24 = 10 ∧
      CGRowArithmetic.buyer w % 24 = 10 ∧
      c % 48 = 34 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_signature_iff
        hit).1 h
    have hc48 := sevenRow_c_mod_48 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc48⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41⟩

/-- ResidualUnpaidQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine w-mod-6561 c-mod-576 buyer-window buyer-mod-576 c-mod-64 buyer-mod-64 c-mod-32 buyer-mod-32 c-mod-16 buyer-mod-16 c-mod-8 buyer-mod-8 c-mod-4 buyer-mod-4 c-mod-2 buyer-mod-2 c-mod-3 buyer-mod-3 c-mod-6 buyer-mod-6 c-mod-12 buyer-mod-12 c-mod-24 buyer-mod-24 c-mod-48 signature. -/
theorem residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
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
      c % 9 = 1 ∧
      (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427) ∧
      c % 576 = 82 ∧
      (CGRowArithmetic.buyer w < c ∧
          c < 2 ^ 30 * CGRowArithmetic.buyer w) ∧
      CGRowArithmetic.buyer w % 576 = 82 ∧
      c % 64 = 18 ∧
      CGRowArithmetic.buyer w % 64 = 18 ∧
      c % 32 = 18 ∧
      CGRowArithmetic.buyer w % 32 = 18 ∧
      c % 16 = 2 ∧
      CGRowArithmetic.buyer w % 16 = 2 ∧
      c % 8 = 2 ∧
      CGRowArithmetic.buyer w % 8 = 2 ∧
      c % 4 = 2 ∧
      CGRowArithmetic.buyer w % 4 = 2 ∧
      c % 2 = 0 ∧
      CGRowArithmetic.buyer w % 2 = 0 ∧
      c % 3 = 1 ∧
      CGRowArithmetic.buyer w % 3 = 1 ∧
      c % 6 = 4 ∧
      CGRowArithmetic.buyer w % 6 = 4 ∧
      c % 12 = 10 ∧
      CGRowArithmetic.buyer w % 12 = 10 ∧
      c % 24 = 10 ∧
      CGRowArithmetic.buyer w % 24 = 10 ∧
      c % 48 = 34 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_signature_iff
        hit).1 h
    have hc48 := sevenRow_c_mod_48 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc48⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41⟩

/-- ResidualUnpaidAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine w-mod-6561 c-mod-576 buyer-window buyer-mod-576 c-mod-64 buyer-mod-64 c-mod-32 buyer-mod-32 c-mod-16 buyer-mod-16 c-mod-8 buyer-mod-8 c-mod-4 buyer-mod-4 c-mod-2 buyer-mod-2 c-mod-3 buyer-mod-3 c-mod-6 buyer-mod-6 c-mod-12 buyer-mod-12 c-mod-24 buyer-mod-24 c-mod-48 signature. -/
theorem residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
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
      c % 9 = 1 ∧
      (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427) ∧
      c % 576 = 82 ∧
      (CGRowArithmetic.buyer w < c ∧
          c < 2 ^ 30 * CGRowArithmetic.buyer w) ∧
      CGRowArithmetic.buyer w % 576 = 82 ∧
      c % 64 = 18 ∧
      CGRowArithmetic.buyer w % 64 = 18 ∧
      c % 32 = 18 ∧
      CGRowArithmetic.buyer w % 32 = 18 ∧
      c % 16 = 2 ∧
      CGRowArithmetic.buyer w % 16 = 2 ∧
      c % 8 = 2 ∧
      CGRowArithmetic.buyer w % 8 = 2 ∧
      c % 4 = 2 ∧
      CGRowArithmetic.buyer w % 4 = 2 ∧
      c % 2 = 0 ∧
      CGRowArithmetic.buyer w % 2 = 0 ∧
      c % 3 = 1 ∧
      CGRowArithmetic.buyer w % 3 = 1 ∧
      c % 6 = 4 ∧
      CGRowArithmetic.buyer w % 6 = 4 ∧
      c % 12 = 10 ∧
      CGRowArithmetic.buyer w % 12 = 10 ∧
      c % 24 = 10 ∧
      CGRowArithmetic.buyer w % 24 = 10 ∧
      c % 48 = 34 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_signature_iff
        hit).1 h
    have hc48 := sevenRow_c_mod_48 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc48⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41⟩

/-- ResidualQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine w-mod-6561 c-mod-576 buyer-window buyer-mod-576 c-mod-64 buyer-mod-64 c-mod-32 buyer-mod-32 c-mod-16 buyer-mod-16 c-mod-8 buyer-mod-8 c-mod-4 buyer-mod-4 c-mod-2 buyer-mod-2 c-mod-3 buyer-mod-3 c-mod-6 buyer-mod-6 c-mod-12 buyer-mod-12 c-mod-24 buyer-mod-24 c-mod-48 signature. -/
theorem residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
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
      c % 9 = 1 ∧
      (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427) ∧
      c % 576 = 82 ∧
      (CGRowArithmetic.buyer w < c ∧
          c < 2 ^ 30 * CGRowArithmetic.buyer w) ∧
      CGRowArithmetic.buyer w % 576 = 82 ∧
      c % 64 = 18 ∧
      CGRowArithmetic.buyer w % 64 = 18 ∧
      c % 32 = 18 ∧
      CGRowArithmetic.buyer w % 32 = 18 ∧
      c % 16 = 2 ∧
      CGRowArithmetic.buyer w % 16 = 2 ∧
      c % 8 = 2 ∧
      CGRowArithmetic.buyer w % 8 = 2 ∧
      c % 4 = 2 ∧
      CGRowArithmetic.buyer w % 4 = 2 ∧
      c % 2 = 0 ∧
      CGRowArithmetic.buyer w % 2 = 0 ∧
      c % 3 = 1 ∧
      CGRowArithmetic.buyer w % 3 = 1 ∧
      c % 6 = 4 ∧
      CGRowArithmetic.buyer w % 6 = 4 ∧
      c % 12 = 10 ∧
      CGRowArithmetic.buyer w % 12 = 10 ∧
      c % 24 = 10 ∧
      CGRowArithmetic.buyer w % 24 = 10 ∧
      c % 48 = 34 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_signature_iff
        hit).1 h
    have hc48 := sevenRow_c_mod_48 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc48⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41⟩

/-- ResidualAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine w-mod-6561 c-mod-576 buyer-window buyer-mod-576 c-mod-64 buyer-mod-64 c-mod-32 buyer-mod-32 c-mod-16 buyer-mod-16 c-mod-8 buyer-mod-8 c-mod-4 buyer-mod-4 c-mod-2 buyer-mod-2 c-mod-3 buyer-mod-3 c-mod-6 buyer-mod-6 c-mod-12 buyer-mod-12 c-mod-24 buyer-mod-24 c-mod-48 signature. -/
theorem residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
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
      c % 9 = 1 ∧
      (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427) ∧
      c % 576 = 82 ∧
      (CGRowArithmetic.buyer w < c ∧
          c < 2 ^ 30 * CGRowArithmetic.buyer w) ∧
      CGRowArithmetic.buyer w % 576 = 82 ∧
      c % 64 = 18 ∧
      CGRowArithmetic.buyer w % 64 = 18 ∧
      c % 32 = 18 ∧
      CGRowArithmetic.buyer w % 32 = 18 ∧
      c % 16 = 2 ∧
      CGRowArithmetic.buyer w % 16 = 2 ∧
      c % 8 = 2 ∧
      CGRowArithmetic.buyer w % 8 = 2 ∧
      c % 4 = 2 ∧
      CGRowArithmetic.buyer w % 4 = 2 ∧
      c % 2 = 0 ∧
      CGRowArithmetic.buyer w % 2 = 0 ∧
      c % 3 = 1 ∧
      CGRowArithmetic.buyer w % 3 = 1 ∧
      c % 6 = 4 ∧
      CGRowArithmetic.buyer w % 6 = 4 ∧
      c % 12 = 10 ∧
      CGRowArithmetic.buyer w % 12 = 10 ∧
      c % 24 = 10 ∧
      CGRowArithmetic.buyer w % 24 = 10 ∧
      c % 48 = 34 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_signature_iff
        hit).1 h
    have hc48 := sevenRow_c_mod_48 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc48⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41⟩

/-- Collapsed with failure of row-owner Paid is
impossible. -/
theorem collapsed_not_ownerPaid_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧ ¬ RowOwnerPaid c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.collapsed_not_ownerPaid_buyerMod24Signature_impossible
    hit
theorem ownerPaid_unpaid_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.ownerPaid_unpaid_buyerMod24Signature_impossible
    hit
theorem not_ownerPaid_not_unpaid_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_ownerPaid_not_unpaid_buyerMod24Signature_impossible
    hit
theorem not_ownerPaid_not_cheaper_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_ownerPaid_not_cheaper_buyerMod24Signature_impossible
    hit
theorem not_ownerPaid_not_twoIff_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_ownerPaid_not_twoIff_buyerMod24Signature_impossible
    hit
theorem not_cheaper_not_quotient_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_cheaper_not_quotient_buyerMod24Signature_impossible
    hit
theorem not_twoIff_quotient_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_twoIff_quotient_buyerMod24Signature_impossible
    hit
theorem ownerPaid_cheaper_twoIff_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.ownerPaid_cheaper_twoIff_buyerMod24Signature_impossible
    hit
theorem discounted_not_cheaper_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (Discounted c ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.discounted_not_cheaper_buyerMod24Signature_impossible
    hit
theorem not_discounted_cheaper_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ Discounted c ∧ weight c < weight (CGRowArithmetic.buyer w)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_discounted_cheaper_buyerMod24Signature_impossible
    hit
theorem singleIff_not_quotient_not_unpaid_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.singleIff_not_quotient_not_unpaid_buyerMod24Signature_impossible
    hit
theorem not_singleIff_quotient_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_singleIff_quotient_buyerMod24Signature_impossible
    hit
theorem not_singleIff_unpaid_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_singleIff_unpaid_buyerMod24Signature_impossible
    hit
theorem cheaperSingleIff_not_quotient_not_unpaid_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.cheaperSingleIff_not_quotient_not_unpaid_buyerMod24Signature_impossible
    hit
theorem not_cheaperSingleIff_quotient_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_cheaperSingleIff_quotient_buyerMod24Signature_impossible
    hit
theorem not_cheaperSingleIff_unpaid_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_cheaperSingleIff_unpaid_buyerMod24Signature_impossible
    hit
theorem alien_quotient_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((∃ h, AlienWitnessOwner h c w) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.alien_quotient_buyerMod24Signature_impossible
    hit
theorem not_alien_not_quotient_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (∃ h, AlienWitnessOwner h c w) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_alien_not_quotient_buyerMod24Signature_impossible
    hit
theorem witnessUnique_not_quotient_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (WitnessOwnerUnique c ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.witnessUnique_not_quotient_buyerMod24Signature_impossible
    hit
theorem not_witnessUnique_quotient_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ WitnessOwnerUnique c ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_witnessUnique_quotient_buyerMod24Signature_impossible
    hit
theorem pickUnique_not_witnessUnique_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (PickUnique c ∧ ¬ WitnessOwnerUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.pickUnique_not_witnessUnique_buyerMod24Signature_impossible
    hit
theorem not_pickUnique_witnessUnique_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ PickUnique c ∧ WitnessOwnerUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_pickUnique_witnessUnique_buyerMod24Signature_impossible
    hit
theorem witnessExists_not_discounted_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((∃ h, WitnessOwner h c) ∧ ¬ Discounted c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.witnessExists_not_discounted_buyerMod24Signature_impossible
    hit
theorem not_witnessExists_discounted_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (∃ h, WitnessOwner h c) ∧ Discounted c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_witnessExists_discounted_buyerMod24Signature_impossible
    hit
theorem not_ownOne_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ Row314OwnTwoLift.OwnOne c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_ownOne_buyerMod24Signature_impossible
    hit
theorem not_priceDiscountedIff_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
        Discounted c)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_priceDiscountedIff_buyerMod24Signature_impossible
    hit
theorem not_terminalMatch_cMod48Signature_impossible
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
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_terminalMatch_buyerMod24Signature_impossible
    hit
theorem not_cModNine_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 9 = 1) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_cModNine_buyerMod24Signature_impossible
    hit
theorem not_wMod_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_wMod_buyerMod24Signature_impossible
    hit
theorem not_cMod576_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 576 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_cMod576_buyerMod24Signature_impossible
    hit
theorem not_buyerWindow_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (CGRowArithmetic.buyer w < c ∧
        c < 2 ^ 30 * CGRowArithmetic.buyer w)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_buyerWindow_buyerMod24Signature_impossible
    hit
theorem not_buyerMod576_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 576 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_buyerMod576_buyerMod24Signature_impossible
    hit
theorem not_cMod64_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 64 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_cMod64_buyerMod24Signature_impossible
    hit
theorem not_buyerMod64_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 64 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_buyerMod64_buyerMod24Signature_impossible
    hit
theorem not_cMod32_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 32 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_cMod32_buyerMod24Signature_impossible
    hit
theorem not_buyerMod32_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 32 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_buyerMod32_buyerMod24Signature_impossible
    hit
theorem not_cMod16_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 16 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_cMod16_buyerMod24Signature_impossible
    hit
theorem not_buyerMod16_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 16 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_buyerMod16_buyerMod24Signature_impossible
    hit
theorem not_cMod8_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 8 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_cMod8_buyerMod24Signature_impossible
    hit
theorem not_buyerMod8_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 8 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_buyerMod8_buyerMod24Signature_impossible
    hit
theorem not_cMod4_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 4 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_cMod4_buyerMod24Signature_impossible
    hit
theorem not_buyerMod4_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 4 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_buyerMod4_buyerMod24Signature_impossible
    hit
theorem not_cMod2_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 2 = 0) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_cMod2_buyerMod24Signature_impossible
    hit
theorem not_buyerMod2_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 2 = 0) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_buyerMod2_buyerMod24Signature_impossible
    hit
theorem not_cMod3_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 3 = 1) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_cMod3_buyerMod24Signature_impossible
    hit
theorem not_buyerMod3_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 3 = 1) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_buyerMod3_buyerMod24Signature_impossible
    hit
theorem not_cMod6_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 6 = 4) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_cMod6_buyerMod24Signature_impossible
    hit
theorem not_buyerMod6_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 6 = 4) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_buyerMod6_buyerMod24Signature_impossible
    hit
theorem not_cMod12_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 12 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_cMod12_buyerMod24Signature_impossible
    hit
theorem not_buyerMod12_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 12 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_buyerMod12_buyerMod24Signature_impossible
    hit
theorem not_cMod24_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 24 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_cMod24_buyerMod24Signature_impossible
    hit
theorem not_buyerMod24_cMod48Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 24 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24SigRecovery.not_buyerMod24_impossible
    hit


/-- Failure of c % 48 = 34 on a seven-row
helper is impossible. -/
theorem not_cMod48_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 48 = 34) := by
  intro hnot
  exact hnot
    (sevenRow_c_mod_48 hit)

/-- The six owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien witness-uniqueness pick-uniqueness witness-owner-existence OwnOne price-Discounted-iff terminal-match c-mod-nine w-mod-6561 c-mod-576 buyer-window buyer-mod-576 c-mod-64 buyer-mod-64 c-mod-32 buyer-mod-32 c-mod-16 buyer-mod-16 c-mod-8 buyer-mod-8 c-mod-4 buyer-mod-4 c-mod-2 buyer-mod-2 c-mod-3 buyer-mod-3 c-mod-6 buyer-mod-6 c-mod-12 buyer-mod-12 c-mod-24 buyer-mod-24 c-mod-48
signatures cover every seven-row helper. -/
theorem ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_cover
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
        c % 9 = 1 ∧
        (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427) ∧
        c % 576 = 82 ∧
        (CGRowArithmetic.buyer w < c ∧
          c < 2 ^ 30 * CGRowArithmetic.buyer w) ∧
        CGRowArithmetic.buyer w % 576 = 82 ∧
        c % 64 = 18 ∧
        CGRowArithmetic.buyer w % 64 = 18 ∧
        c % 32 = 18 ∧
        CGRowArithmetic.buyer w % 32 = 18 ∧
        c % 16 = 2 ∧
        CGRowArithmetic.buyer w % 16 = 2 ∧
        c % 8 = 2 ∧
        CGRowArithmetic.buyer w % 8 = 2 ∧
        c % 4 = 2 ∧
        CGRowArithmetic.buyer w % 4 = 2 ∧
        c % 2 = 0 ∧
        CGRowArithmetic.buyer w % 2 = 0 ∧
        c % 3 = 1 ∧
        CGRowArithmetic.buyer w % 3 = 1 ∧
        c % 6 = 4 ∧
        CGRowArithmetic.buyer w % 6 = 4 ∧
        c % 12 = 10 ∧
        CGRowArithmetic.buyer w % 12 = 10 ∧
        c % 24 = 10 ∧
        CGRowArithmetic.buyer w % 24 = 10 ∧
        c % 48 = 34) ∨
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
        c % 9 = 1 ∧
        (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427) ∧
        c % 576 = 82 ∧
        (CGRowArithmetic.buyer w < c ∧
          c < 2 ^ 30 * CGRowArithmetic.buyer w) ∧
        CGRowArithmetic.buyer w % 576 = 82 ∧
        c % 64 = 18 ∧
        CGRowArithmetic.buyer w % 64 = 18 ∧
        c % 32 = 18 ∧
        CGRowArithmetic.buyer w % 32 = 18 ∧
        c % 16 = 2 ∧
        CGRowArithmetic.buyer w % 16 = 2 ∧
        c % 8 = 2 ∧
        CGRowArithmetic.buyer w % 8 = 2 ∧
        c % 4 = 2 ∧
        CGRowArithmetic.buyer w % 4 = 2 ∧
        c % 2 = 0 ∧
        CGRowArithmetic.buyer w % 2 = 0 ∧
        c % 3 = 1 ∧
        CGRowArithmetic.buyer w % 3 = 1 ∧
        c % 6 = 4 ∧
        CGRowArithmetic.buyer w % 6 = 4 ∧
        c % 12 = 10 ∧
        CGRowArithmetic.buyer w % 12 = 10 ∧
        c % 24 = 10 ∧
        CGRowArithmetic.buyer w % 24 = 10 ∧
        c % 48 = 34) ∨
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
        c % 9 = 1 ∧
        (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427) ∧
        c % 576 = 82 ∧
        (CGRowArithmetic.buyer w < c ∧
          c < 2 ^ 30 * CGRowArithmetic.buyer w) ∧
        CGRowArithmetic.buyer w % 576 = 82 ∧
        c % 64 = 18 ∧
        CGRowArithmetic.buyer w % 64 = 18 ∧
        c % 32 = 18 ∧
        CGRowArithmetic.buyer w % 32 = 18 ∧
        c % 16 = 2 ∧
        CGRowArithmetic.buyer w % 16 = 2 ∧
        c % 8 = 2 ∧
        CGRowArithmetic.buyer w % 8 = 2 ∧
        c % 4 = 2 ∧
        CGRowArithmetic.buyer w % 4 = 2 ∧
        c % 2 = 0 ∧
        CGRowArithmetic.buyer w % 2 = 0 ∧
        c % 3 = 1 ∧
        CGRowArithmetic.buyer w % 3 = 1 ∧
        c % 6 = 4 ∧
        CGRowArithmetic.buyer w % 6 = 4 ∧
        c % 12 = 10 ∧
        CGRowArithmetic.buyer w % 12 = 10 ∧
        c % 24 = 10 ∧
        CGRowArithmetic.buyer w % 24 = 10 ∧
        c % 48 = 34) ∨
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
        c % 9 = 1 ∧
        (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427) ∧
        c % 576 = 82 ∧
        (CGRowArithmetic.buyer w < c ∧
          c < 2 ^ 30 * CGRowArithmetic.buyer w) ∧
        CGRowArithmetic.buyer w % 576 = 82 ∧
        c % 64 = 18 ∧
        CGRowArithmetic.buyer w % 64 = 18 ∧
        c % 32 = 18 ∧
        CGRowArithmetic.buyer w % 32 = 18 ∧
        c % 16 = 2 ∧
        CGRowArithmetic.buyer w % 16 = 2 ∧
        c % 8 = 2 ∧
        CGRowArithmetic.buyer w % 8 = 2 ∧
        c % 4 = 2 ∧
        CGRowArithmetic.buyer w % 4 = 2 ∧
        c % 2 = 0 ∧
        CGRowArithmetic.buyer w % 2 = 0 ∧
        c % 3 = 1 ∧
        CGRowArithmetic.buyer w % 3 = 1 ∧
        c % 6 = 4 ∧
        CGRowArithmetic.buyer w % 6 = 4 ∧
        c % 12 = 10 ∧
        CGRowArithmetic.buyer w % 12 = 10 ∧
        c % 24 = 10 ∧
        CGRowArithmetic.buyer w % 24 = 10 ∧
        c % 48 = 34) ∨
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
        c % 9 = 1 ∧
        (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427) ∧
        c % 576 = 82 ∧
        (CGRowArithmetic.buyer w < c ∧
          c < 2 ^ 30 * CGRowArithmetic.buyer w) ∧
        CGRowArithmetic.buyer w % 576 = 82 ∧
        c % 64 = 18 ∧
        CGRowArithmetic.buyer w % 64 = 18 ∧
        c % 32 = 18 ∧
        CGRowArithmetic.buyer w % 32 = 18 ∧
        c % 16 = 2 ∧
        CGRowArithmetic.buyer w % 16 = 2 ∧
        c % 8 = 2 ∧
        CGRowArithmetic.buyer w % 8 = 2 ∧
        c % 4 = 2 ∧
        CGRowArithmetic.buyer w % 4 = 2 ∧
        c % 2 = 0 ∧
        CGRowArithmetic.buyer w % 2 = 0 ∧
        c % 3 = 1 ∧
        CGRowArithmetic.buyer w % 3 = 1 ∧
        c % 6 = 4 ∧
        CGRowArithmetic.buyer w % 6 = 4 ∧
        c % 12 = 10 ∧
        CGRowArithmetic.buyer w % 12 = 10 ∧
        c % 24 = 10 ∧
        CGRowArithmetic.buyer w % 24 = 10 ∧
        c % 48 = 34) ∨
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
        c % 9 = 1 ∧
        (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427) ∧
        c % 576 = 82 ∧
        (CGRowArithmetic.buyer w < c ∧
          c < 2 ^ 30 * CGRowArithmetic.buyer w) ∧
        CGRowArithmetic.buyer w % 576 = 82 ∧
        c % 64 = 18 ∧
        CGRowArithmetic.buyer w % 64 = 18 ∧
        c % 32 = 18 ∧
        CGRowArithmetic.buyer w % 32 = 18 ∧
        c % 16 = 2 ∧
        CGRowArithmetic.buyer w % 16 = 2 ∧
        c % 8 = 2 ∧
        CGRowArithmetic.buyer w % 8 = 2 ∧
        c % 4 = 2 ∧
        CGRowArithmetic.buyer w % 4 = 2 ∧
        c % 2 = 0 ∧
        CGRowArithmetic.buyer w % 2 = 0 ∧
        c % 3 = 1 ∧
        CGRowArithmetic.buyer w % 3 = 1 ∧
        c % 6 = 4 ∧
        CGRowArithmetic.buyer w % 6 = 4 ∧
        c % 12 = 10 ∧
        CGRowArithmetic.buyer w % 12 = 10 ∧
        c % 24 = 10 ∧
        CGRowArithmetic.buyer w % 24 = 10 ∧
        c % 48 = 34) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
        hit).1 h.1)))))

#print axioms collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
#print axioms collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
#print axioms residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
#print axioms residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
#print axioms residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
#print axioms residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_iff
#print axioms collapsed_not_ownerPaid_cMod48Signature_impossible
#print axioms ownerPaid_unpaid_cMod48Signature_impossible
#print axioms not_ownerPaid_not_unpaid_cMod48Signature_impossible
#print axioms not_ownerPaid_not_cheaper_cMod48Signature_impossible
#print axioms not_ownerPaid_not_twoIff_cMod48Signature_impossible
#print axioms not_cheaper_not_quotient_cMod48Signature_impossible
#print axioms not_twoIff_quotient_cMod48Signature_impossible
#print axioms ownerPaid_cheaper_twoIff_cMod48Signature_impossible
#print axioms discounted_not_cheaper_cMod48Signature_impossible
#print axioms not_discounted_cheaper_cMod48Signature_impossible
#print axioms singleIff_not_quotient_not_unpaid_cMod48Signature_impossible
#print axioms not_singleIff_quotient_cMod48Signature_impossible
#print axioms not_singleIff_unpaid_cMod48Signature_impossible
#print axioms cheaperSingleIff_not_quotient_not_unpaid_cMod48Signature_impossible
#print axioms not_cheaperSingleIff_quotient_cMod48Signature_impossible
#print axioms not_cheaperSingleIff_unpaid_cMod48Signature_impossible
#print axioms alien_quotient_cMod48Signature_impossible
#print axioms not_alien_not_quotient_cMod48Signature_impossible
#print axioms witnessUnique_not_quotient_cMod48Signature_impossible
#print axioms not_witnessUnique_quotient_cMod48Signature_impossible
#print axioms pickUnique_not_witnessUnique_cMod48Signature_impossible
#print axioms not_pickUnique_witnessUnique_cMod48Signature_impossible
#print axioms witnessExists_not_discounted_cMod48Signature_impossible
#print axioms not_witnessExists_discounted_cMod48Signature_impossible
#print axioms not_ownOne_cMod48Signature_impossible
#print axioms not_priceDiscountedIff_cMod48Signature_impossible
#print axioms not_terminalMatch_cMod48Signature_impossible
#print axioms not_cModNine_cMod48Signature_impossible
#print axioms not_wMod_cMod48Signature_impossible
#print axioms not_cMod576_cMod48Signature_impossible
#print axioms not_buyerWindow_cMod48Signature_impossible
#print axioms not_buyerMod576_cMod48Signature_impossible
#print axioms not_cMod64_cMod48Signature_impossible
#print axioms not_buyerMod64_cMod48Signature_impossible
#print axioms not_cMod32_cMod48Signature_impossible
#print axioms not_buyerMod32_cMod48Signature_impossible
#print axioms not_cMod16_cMod48Signature_impossible
#print axioms not_buyerMod16_cMod48Signature_impossible
#print axioms not_cMod8_cMod48Signature_impossible
#print axioms not_buyerMod8_cMod48Signature_impossible
#print axioms not_cMod4_cMod48Signature_impossible
#print axioms sevenRow_c_mod_48
#print axioms not_buyerMod4_cMod48Signature_impossible
#print axioms not_cMod2_cMod48Signature_impossible
#print axioms not_buyerMod2_cMod48Signature_impossible
#print axioms not_cMod3_cMod48Signature_impossible
#print axioms not_buyerMod3_cMod48Signature_impossible
#print axioms not_cMod6_cMod48Signature_impossible
#print axioms not_buyerMod6_cMod48Signature_impossible
#print axioms not_cMod12_cMod48Signature_impossible
#print axioms not_buyerMod12_cMod48Signature_impossible
#print axioms not_cMod24_cMod48Signature_impossible
#print axioms not_buyerMod24_cMod48Signature_impossible
#print axioms not_cMod48_impossible
#print axioms ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24C48SigRecovery
