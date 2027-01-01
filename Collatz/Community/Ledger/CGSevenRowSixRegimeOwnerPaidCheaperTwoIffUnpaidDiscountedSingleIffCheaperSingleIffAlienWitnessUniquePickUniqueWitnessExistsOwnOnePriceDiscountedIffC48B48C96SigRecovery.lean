import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery
import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC24B24C48SigRecovery
import Collatz.Community.Ledger.CGWitnessQuotientUnique
import Collatz.Community.Ledger.CGWitnessPickUnique
import Collatz.Community.Ledger.CGSevenRowSixRegimeSplit
import Collatz.Community.Ledger.CGSevenRowIffFailure
import Collatz.Community.Ledger.CGSevenRowTerminal
import Collatz.Community.Ledger.CGSevenRowWitness
import Collatz.Community.Ledger.CGSixRowPriceIff
import Collatz.Community.Ledger.CGRowArithmetic

/-! Six-regime signature recovery with c-mod-96
for the conditional discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing the buyer-mod-48 slice.
Each regime is recovered from its signature incl.
c % 96 = 82; remaining combinations are
impossible, grouped as before plus failure of
c % 96 = 82. Quotient/witness-owner/pick
uniqueness itself, satisfiability, necessity
projection over all 71 forms, and unconditional
full two iff remain open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48C96SigRecovery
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
`c % 96 = 82`, from `c % 576 = 82`. -/
theorem sevenRow_c_mod_96 {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) :
    c % 96 = 82 := by
  have h := CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTMod9C576SigRecovery.sevenRow_c_mod_576 hit
  omega

/-- CollapsedQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine w-mod-6561 c-mod-576 buyer-window buyer-mod-576 c-mod-64 buyer-mod-64 c-mod-32 buyer-mod-32 c-mod-16 buyer-mod-16 c-mod-8 buyer-mod-8 c-mod-4 buyer-mod-4 c-mod-2 buyer-mod-2 c-mod-3 buyer-mod-3 c-mod-6 buyer-mod-6 c-mod-12 buyer-mod-12 c-mod-24 buyer-mod-24 c-mod-48 buyer-mod-48 c-mod-96 signature. -/
theorem collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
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
      c % 48 = 34 ∧
      CGRowArithmetic.buyer w % 48 = 34 ∧
      c % 96 = 82 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_signature_iff
        hit).1 h
    have hc96 := sevenRow_c_mod_96 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc96⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43⟩

/-- CollapsedAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine w-mod-6561 c-mod-576 buyer-window buyer-mod-576 c-mod-64 buyer-mod-64 c-mod-32 buyer-mod-32 c-mod-16 buyer-mod-16 c-mod-8 buyer-mod-8 c-mod-4 buyer-mod-4 c-mod-2 buyer-mod-2 c-mod-3 buyer-mod-3 c-mod-6 buyer-mod-6 c-mod-12 buyer-mod-12 c-mod-24 buyer-mod-24 c-mod-48 buyer-mod-48 c-mod-96 signature. -/
theorem collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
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
      c % 48 = 34 ∧
      CGRowArithmetic.buyer w % 48 = 34 ∧
      c % 96 = 82 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_signature_iff
        hit).1 h
    have hc96 := sevenRow_c_mod_96 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc96⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43⟩

/-- ResidualUnpaidQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine w-mod-6561 c-mod-576 buyer-window buyer-mod-576 c-mod-64 buyer-mod-64 c-mod-32 buyer-mod-32 c-mod-16 buyer-mod-16 c-mod-8 buyer-mod-8 c-mod-4 buyer-mod-4 c-mod-2 buyer-mod-2 c-mod-3 buyer-mod-3 c-mod-6 buyer-mod-6 c-mod-12 buyer-mod-12 c-mod-24 buyer-mod-24 c-mod-48 buyer-mod-48 c-mod-96 signature. -/
theorem residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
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
      c % 48 = 34 ∧
      CGRowArithmetic.buyer w % 48 = 34 ∧
      c % 96 = 82 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_signature_iff
        hit).1 h
    have hc96 := sevenRow_c_mod_96 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc96⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43⟩

/-- ResidualUnpaidAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine w-mod-6561 c-mod-576 buyer-window buyer-mod-576 c-mod-64 buyer-mod-64 c-mod-32 buyer-mod-32 c-mod-16 buyer-mod-16 c-mod-8 buyer-mod-8 c-mod-4 buyer-mod-4 c-mod-2 buyer-mod-2 c-mod-3 buyer-mod-3 c-mod-6 buyer-mod-6 c-mod-12 buyer-mod-12 c-mod-24 buyer-mod-24 c-mod-48 buyer-mod-48 c-mod-96 signature. -/
theorem residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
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
      c % 48 = 34 ∧
      CGRowArithmetic.buyer w % 48 = 34 ∧
      c % 96 = 82 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_signature_iff
        hit).1 h
    have hc96 := sevenRow_c_mod_96 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc96⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43⟩

/-- ResidualQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine w-mod-6561 c-mod-576 buyer-window buyer-mod-576 c-mod-64 buyer-mod-64 c-mod-32 buyer-mod-32 c-mod-16 buyer-mod-16 c-mod-8 buyer-mod-8 c-mod-4 buyer-mod-4 c-mod-2 buyer-mod-2 c-mod-3 buyer-mod-3 c-mod-6 buyer-mod-6 c-mod-12 buyer-mod-12 c-mod-24 buyer-mod-24 c-mod-48 buyer-mod-48 c-mod-96 signature. -/
theorem residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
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
      c % 48 = 34 ∧
      CGRowArithmetic.buyer w % 48 = 34 ∧
      c % 96 = 82 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_signature_iff
        hit).1 h
    have hc96 := sevenRow_c_mod_96 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc96⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43⟩

/-- ResidualAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness
witness-owner-existence OwnOne price-Discounted-iff terminal-match
c-mod-nine w-mod-6561 c-mod-576 buyer-window buyer-mod-576 c-mod-64 buyer-mod-64 c-mod-32 buyer-mod-32 c-mod-16 buyer-mod-16 c-mod-8 buyer-mod-8 c-mod-4 buyer-mod-4 c-mod-2 buyer-mod-2 c-mod-3 buyer-mod-3 c-mod-6 buyer-mod-6 c-mod-12 buyer-mod-12 c-mod-24 buyer-mod-24 c-mod-48 buyer-mod-48 c-mod-96 signature. -/
theorem residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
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
      c % 48 = 34 ∧
      CGRowArithmetic.buyer w % 48 = 34 ∧
      c % 96 = 82 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_signature_iff
        hit).1 h
    have hc96 := sevenRow_c_mod_96 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc96⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43⟩

/-- Collapsed with failure of row-owner Paid is
impossible. -/
theorem collapsed_not_ownerPaid_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧ ¬ RowOwnerPaid c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.collapsed_not_ownerPaid_buyerMod48Signature_impossible
    hit
theorem ownerPaid_unpaid_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.ownerPaid_unpaid_buyerMod48Signature_impossible
    hit
theorem not_ownerPaid_not_unpaid_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_ownerPaid_not_unpaid_buyerMod48Signature_impossible
    hit
theorem not_ownerPaid_not_cheaper_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_ownerPaid_not_cheaper_buyerMod48Signature_impossible
    hit
theorem not_ownerPaid_not_twoIff_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_ownerPaid_not_twoIff_buyerMod48Signature_impossible
    hit
theorem not_cheaper_not_quotient_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cheaper_not_quotient_buyerMod48Signature_impossible
    hit
theorem not_twoIff_quotient_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_twoIff_quotient_buyerMod48Signature_impossible
    hit
theorem ownerPaid_cheaper_twoIff_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.ownerPaid_cheaper_twoIff_buyerMod48Signature_impossible
    hit
theorem discounted_not_cheaper_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (Discounted c ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.discounted_not_cheaper_buyerMod48Signature_impossible
    hit
theorem not_discounted_cheaper_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ Discounted c ∧ weight c < weight (CGRowArithmetic.buyer w)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_discounted_cheaper_buyerMod48Signature_impossible
    hit
theorem singleIff_not_quotient_not_unpaid_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.singleIff_not_quotient_not_unpaid_buyerMod48Signature_impossible
    hit
theorem not_singleIff_quotient_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_singleIff_quotient_buyerMod48Signature_impossible
    hit
theorem not_singleIff_unpaid_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_singleIff_unpaid_buyerMod48Signature_impossible
    hit
theorem cheaperSingleIff_not_quotient_not_unpaid_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.cheaperSingleIff_not_quotient_not_unpaid_buyerMod48Signature_impossible
    hit
theorem not_cheaperSingleIff_quotient_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cheaperSingleIff_quotient_buyerMod48Signature_impossible
    hit
theorem not_cheaperSingleIff_unpaid_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cheaperSingleIff_unpaid_buyerMod48Signature_impossible
    hit
theorem alien_quotient_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((∃ h, AlienWitnessOwner h c w) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.alien_quotient_buyerMod48Signature_impossible
    hit
theorem not_alien_not_quotient_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (∃ h, AlienWitnessOwner h c w) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_alien_not_quotient_buyerMod48Signature_impossible
    hit
theorem witnessUnique_not_quotient_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (WitnessOwnerUnique c ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.witnessUnique_not_quotient_buyerMod48Signature_impossible
    hit
theorem not_witnessUnique_quotient_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ WitnessOwnerUnique c ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_witnessUnique_quotient_buyerMod48Signature_impossible
    hit
theorem pickUnique_not_witnessUnique_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (PickUnique c ∧ ¬ WitnessOwnerUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.pickUnique_not_witnessUnique_buyerMod48Signature_impossible
    hit
theorem not_pickUnique_witnessUnique_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ PickUnique c ∧ WitnessOwnerUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_pickUnique_witnessUnique_buyerMod48Signature_impossible
    hit
theorem witnessExists_not_discounted_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((∃ h, WitnessOwner h c) ∧ ¬ Discounted c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.witnessExists_not_discounted_buyerMod48Signature_impossible
    hit
theorem not_witnessExists_discounted_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (∃ h, WitnessOwner h c) ∧ Discounted c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_witnessExists_discounted_buyerMod48Signature_impossible
    hit
theorem not_ownOne_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ Row314OwnTwoLift.OwnOne c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_ownOne_buyerMod48Signature_impossible
    hit
theorem not_priceDiscountedIff_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
        Discounted c)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_priceDiscountedIff_buyerMod48Signature_impossible
    hit
theorem not_terminalMatch_cMod96Signature_impossible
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
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_terminalMatch_buyerMod48Signature_impossible
    hit
theorem not_cModNine_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 9 = 1) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cModNine_buyerMod48Signature_impossible
    hit
theorem not_wMod_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_wMod_buyerMod48Signature_impossible
    hit
theorem not_cMod576_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 576 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cMod576_buyerMod48Signature_impossible
    hit
theorem not_buyerWindow_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (CGRowArithmetic.buyer w < c ∧
        c < 2 ^ 30 * CGRowArithmetic.buyer w)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_buyerWindow_buyerMod48Signature_impossible
    hit
theorem not_buyerMod576_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 576 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_buyerMod576_buyerMod48Signature_impossible
    hit
theorem not_cMod64_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 64 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cMod64_buyerMod48Signature_impossible
    hit
theorem not_buyerMod64_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 64 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_buyerMod64_buyerMod48Signature_impossible
    hit
theorem not_cMod32_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 32 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cMod32_buyerMod48Signature_impossible
    hit
theorem not_buyerMod32_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 32 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_buyerMod32_buyerMod48Signature_impossible
    hit
theorem not_cMod16_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 16 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cMod16_buyerMod48Signature_impossible
    hit
theorem not_buyerMod16_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 16 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_buyerMod16_buyerMod48Signature_impossible
    hit
theorem not_cMod8_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 8 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cMod8_buyerMod48Signature_impossible
    hit
theorem not_buyerMod8_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 8 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_buyerMod8_buyerMod48Signature_impossible
    hit
theorem not_cMod4_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 4 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cMod4_buyerMod48Signature_impossible
    hit
theorem not_buyerMod4_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 4 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_buyerMod4_buyerMod48Signature_impossible
    hit
theorem not_cMod2_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 2 = 0) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cMod2_buyerMod48Signature_impossible
    hit
theorem not_buyerMod2_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 2 = 0) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_buyerMod2_buyerMod48Signature_impossible
    hit
theorem not_cMod3_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 3 = 1) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cMod3_buyerMod48Signature_impossible
    hit
theorem not_buyerMod3_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 3 = 1) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_buyerMod3_buyerMod48Signature_impossible
    hit
theorem not_cMod6_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 6 = 4) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cMod6_buyerMod48Signature_impossible
    hit
theorem not_buyerMod6_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 6 = 4) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_buyerMod6_buyerMod48Signature_impossible
    hit
theorem not_cMod12_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 12 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cMod12_buyerMod48Signature_impossible
    hit
theorem not_buyerMod12_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 12 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_buyerMod12_buyerMod48Signature_impossible
    hit
theorem not_cMod24_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 24 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cMod24_buyerMod48Signature_impossible
    hit
theorem not_buyerMod24_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 24 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_buyerMod24_buyerMod48Signature_impossible
    hit
theorem not_cMod48_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 48 = 34) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_cMod48_buyerMod48Signature_impossible
    hit
theorem not_buyerMod48_cMod96Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 48 = 34) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48SigRecovery.not_buyerMod48_impossible
    hit


/-- Failure of c % 96 = 82 on a seven-row
helper is impossible. -/
theorem not_cMod96_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 96 = 82) := by
  intro hnot
  exact hnot
    (sevenRow_c_mod_96 hit)

/-- The six owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien witness-uniqueness pick-uniqueness witness-owner-existence OwnOne price-Discounted-iff terminal-match c-mod-nine w-mod-6561 c-mod-576 buyer-window buyer-mod-576 c-mod-64 buyer-mod-64 c-mod-32 buyer-mod-32 c-mod-16 buyer-mod-16 c-mod-8 buyer-mod-8 c-mod-4 buyer-mod-4 c-mod-2 buyer-mod-2 c-mod-3 buyer-mod-3 c-mod-6 buyer-mod-6 c-mod-12 buyer-mod-12 c-mod-24 buyer-mod-24 c-mod-48 buyer-mod-48 c-mod-96
signatures cover every seven-row helper. -/
theorem ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_cover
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
        c % 48 = 34 ∧
        CGRowArithmetic.buyer w % 48 = 34 ∧
        c % 96 = 82) ∨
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
        c % 48 = 34 ∧
        CGRowArithmetic.buyer w % 48 = 34 ∧
        c % 96 = 82) ∨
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
        c % 48 = 34 ∧
        CGRowArithmetic.buyer w % 48 = 34 ∧
        c % 96 = 82) ∨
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
        c % 48 = 34 ∧
        CGRowArithmetic.buyer w % 48 = 34 ∧
        c % 96 = 82) ∨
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
        c % 48 = 34 ∧
        CGRowArithmetic.buyer w % 48 = 34 ∧
        c % 96 = 82) ∨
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
        c % 48 = 34 ∧
        CGRowArithmetic.buyer w % 48 = 34 ∧
        c % 96 = 82) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
        hit).1 h.1)))))

#print axioms collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
#print axioms collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
#print axioms residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
#print axioms residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
#print axioms residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
#print axioms residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_iff
#print axioms collapsed_not_ownerPaid_cMod96Signature_impossible
#print axioms ownerPaid_unpaid_cMod96Signature_impossible
#print axioms not_ownerPaid_not_unpaid_cMod96Signature_impossible
#print axioms not_ownerPaid_not_cheaper_cMod96Signature_impossible
#print axioms not_ownerPaid_not_twoIff_cMod96Signature_impossible
#print axioms not_cheaper_not_quotient_cMod96Signature_impossible
#print axioms not_twoIff_quotient_cMod96Signature_impossible
#print axioms ownerPaid_cheaper_twoIff_cMod96Signature_impossible
#print axioms discounted_not_cheaper_cMod96Signature_impossible
#print axioms not_discounted_cheaper_cMod96Signature_impossible
#print axioms singleIff_not_quotient_not_unpaid_cMod96Signature_impossible
#print axioms not_singleIff_quotient_cMod96Signature_impossible
#print axioms not_singleIff_unpaid_cMod96Signature_impossible
#print axioms cheaperSingleIff_not_quotient_not_unpaid_cMod96Signature_impossible
#print axioms not_cheaperSingleIff_quotient_cMod96Signature_impossible
#print axioms not_cheaperSingleIff_unpaid_cMod96Signature_impossible
#print axioms alien_quotient_cMod96Signature_impossible
#print axioms not_alien_not_quotient_cMod96Signature_impossible
#print axioms witnessUnique_not_quotient_cMod96Signature_impossible
#print axioms not_witnessUnique_quotient_cMod96Signature_impossible
#print axioms pickUnique_not_witnessUnique_cMod96Signature_impossible
#print axioms not_pickUnique_witnessUnique_cMod96Signature_impossible
#print axioms witnessExists_not_discounted_cMod96Signature_impossible
#print axioms not_witnessExists_discounted_cMod96Signature_impossible
#print axioms not_ownOne_cMod96Signature_impossible
#print axioms not_priceDiscountedIff_cMod96Signature_impossible
#print axioms not_terminalMatch_cMod96Signature_impossible
#print axioms not_cModNine_cMod96Signature_impossible
#print axioms not_wMod_cMod96Signature_impossible
#print axioms not_cMod576_cMod96Signature_impossible
#print axioms not_buyerWindow_cMod96Signature_impossible
#print axioms not_buyerMod576_cMod96Signature_impossible
#print axioms not_cMod64_cMod96Signature_impossible
#print axioms not_buyerMod64_cMod96Signature_impossible
#print axioms not_cMod32_cMod96Signature_impossible
#print axioms not_buyerMod32_cMod96Signature_impossible
#print axioms not_cMod16_cMod96Signature_impossible
#print axioms not_buyerMod16_cMod96Signature_impossible
#print axioms not_cMod8_cMod96Signature_impossible
#print axioms not_buyerMod8_cMod96Signature_impossible
#print axioms not_cMod4_cMod96Signature_impossible
#print axioms sevenRow_c_mod_96
#print axioms not_buyerMod4_cMod96Signature_impossible
#print axioms not_cMod2_cMod96Signature_impossible
#print axioms not_buyerMod2_cMod96Signature_impossible
#print axioms not_cMod3_cMod96Signature_impossible
#print axioms not_buyerMod3_cMod96Signature_impossible
#print axioms not_cMod6_cMod96Signature_impossible
#print axioms not_buyerMod6_cMod96Signature_impossible
#print axioms not_cMod12_cMod96Signature_impossible
#print axioms not_buyerMod12_cMod96Signature_impossible
#print axioms not_cMod24_cMod96Signature_impossible
#print axioms not_buyerMod24_cMod96Signature_impossible
#print axioms not_cMod48_cMod96Signature_impossible
#print axioms not_buyerMod48_cMod96Signature_impossible
#print axioms not_cMod96_impossible
#print axioms ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffC48B48C96SigRecovery
