import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery
import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus81B576SigRecovery
import Collatz.Community.Ledger.CGWitnessQuotientUnique
import Collatz.Community.Ledger.CGWitnessPickUnique
import Collatz.Community.Ledger.CGSevenRowSixRegimeSplit
import Collatz.Community.Ledger.CGSevenRowIffFailure
import Collatz.Community.Ledger.CGSevenRowTerminal
import Collatz.Community.Ledger.CGSevenRowWitness
import Collatz.Community.Ledger.CGSixRowPriceIff
import Collatz.Community.Ledger.CGRowArithmetic

/-! Six-regime signature, c-plus-eighty-three-buyer mod 576 (n-2d3dd0019b). -/
namespace CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus83B576SigRecovery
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

/-- `(c + 83 * buyer w) % 576 = 552`, from `c % 576 = 82` and
`buyer w % 576 = 82`. -/
theorem sevenRow_c_add_eighty_three_buyer_mod_576 {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) :
    (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 := by
  have hc := CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTMod9C576SigRecovery.sevenRow_c_mod_576 hit
  have hb := CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffBuyerModSigRecovery.sevenRow_buyer_mod_576 hit
  omega
theorem collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_signature_iff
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
      c % 96 = 82 ∧
      CGRowArithmetic.buyer w % 96 = 82 ∧
      c % 192 = 82 ∧
      CGRowArithmetic.buyer w % 192 = 82 ∧
      c % 288 = 82 ∧
      CGRowArithmetic.buyer w % 288 = 82 ∧
      c % 144 = 82 ∧
      CGRowArithmetic.buyer w % 144 = 82 ∧
      c % 72 = 10 ∧
      CGRowArithmetic.buyer w % 72 = 10 ∧
      c % 36 = 10 ∧
      CGRowArithmetic.buyer w % 36 = 10 ∧
      c % 18 = 10 ∧
      CGRowArithmetic.buyer w % 18 = 10 ∧
      CGRowArithmetic.buyer w % 9 = 1 ∧
      (c - CGRowArithmetic.buyer w) % 576 = 0 ∧
      (c + CGRowArithmetic.buyer w) % 576 = 164 ∧
      (c * CGRowArithmetic.buyer w) % 576 = 388 ∧
      (c + 2 * CGRowArithmetic.buyer w) % 576 = 246 ∧
      (c + 3 * CGRowArithmetic.buyer w) % 576 = 328 ∧
      (c + 4 * CGRowArithmetic.buyer w) % 576 = 410 ∧
      (c + 5 * CGRowArithmetic.buyer w) % 576 = 492 ∧
      (c + 6 * CGRowArithmetic.buyer w) % 576 = 574 ∧
      (c + 7 * CGRowArithmetic.buyer w) % 576 = 80 ∧
      (c + 8 * CGRowArithmetic.buyer w) % 576 = 162 ∧
      (c + 9 * CGRowArithmetic.buyer w) % 576 = 244 ∧
      (c + 10 * CGRowArithmetic.buyer w) % 576 = 326 ∧
      (c + 11 * CGRowArithmetic.buyer w) % 576 = 408 ∧
      (c + 12 * CGRowArithmetic.buyer w) % 576 = 490 ∧
      (c + 13 * CGRowArithmetic.buyer w) % 576 = 572 ∧
      (c + 14 * CGRowArithmetic.buyer w) % 576 = 78 ∧
      (c + 15 * CGRowArithmetic.buyer w) % 576 = 160 ∧
      (c + 16 * CGRowArithmetic.buyer w) % 576 = 242 ∧
      (c + 17 * CGRowArithmetic.buyer w) % 576 = 324 ∧
      (c + 18 * CGRowArithmetic.buyer w) % 576 = 406 ∧
      (c + 19 * CGRowArithmetic.buyer w) % 576 = 488 ∧
      (c + 20 * CGRowArithmetic.buyer w) % 576 = 570 ∧
      (c + 21 * CGRowArithmetic.buyer w) % 576 = 76 ∧
      (c + 22 * CGRowArithmetic.buyer w) % 576 = 158 ∧
      (c + 23 * CGRowArithmetic.buyer w) % 576 = 240 ∧
      (c + 24 * CGRowArithmetic.buyer w) % 576 = 322 ∧
      (c + 25 * CGRowArithmetic.buyer w) % 576 = 404 ∧
      (c + 26 * CGRowArithmetic.buyer w) % 576 = 486 ∧
      (c + 27 * CGRowArithmetic.buyer w) % 576 = 568 ∧
      (c + 28 * CGRowArithmetic.buyer w) % 576 = 74 ∧
      (c + 29 * CGRowArithmetic.buyer w) % 576 = 156 ∧
      (c + 30 * CGRowArithmetic.buyer w) % 576 = 238 ∧
      (c + 31 * CGRowArithmetic.buyer w) % 576 = 320 ∧
      (c + 32 * CGRowArithmetic.buyer w) % 576 = 402 ∧
      (c + 33 * CGRowArithmetic.buyer w) % 576 = 484 ∧
      (c + 34 * CGRowArithmetic.buyer w) % 576 = 566 ∧
      (c + 35 * CGRowArithmetic.buyer w) % 576 = 72 ∧
      (c + 36 * CGRowArithmetic.buyer w) % 576 = 154 ∧
      (c + 37 * CGRowArithmetic.buyer w) % 576 = 236 ∧
      (c + 38 * CGRowArithmetic.buyer w) % 576 = 318 ∧
      (c + 39 * CGRowArithmetic.buyer w) % 576 = 400 ∧
      (c + 40 * CGRowArithmetic.buyer w) % 576 = 482 ∧
      (c + 41 * CGRowArithmetic.buyer w) % 576 = 564 ∧
      (c + 42 * CGRowArithmetic.buyer w) % 576 = 70 ∧
      (c + 43 * CGRowArithmetic.buyer w) % 576 = 152 ∧
      (c + 44 * CGRowArithmetic.buyer w) % 576 = 234 ∧
      (c + 45 * CGRowArithmetic.buyer w) % 576 = 316 ∧
      (c + 46 * CGRowArithmetic.buyer w) % 576 = 398 ∧
      (c + 47 * CGRowArithmetic.buyer w) % 576 = 480 ∧
      (c + 48 * CGRowArithmetic.buyer w) % 576 = 562 ∧
      (c + 49 * CGRowArithmetic.buyer w) % 576 = 68 ∧
      (c + 50 * CGRowArithmetic.buyer w) % 576 = 150 ∧
      (c + 51 * CGRowArithmetic.buyer w) % 576 = 232 ∧
      (c + 52 * CGRowArithmetic.buyer w) % 576 = 314 ∧
      (c + 53 * CGRowArithmetic.buyer w) % 576 = 396 ∧
      (c + 54 * CGRowArithmetic.buyer w) % 576 = 478 ∧
      (c + 55 * CGRowArithmetic.buyer w) % 576 = 560 ∧
      (c + 56 * CGRowArithmetic.buyer w) % 576 = 66 ∧
      (c + 57 * CGRowArithmetic.buyer w) % 576 = 148 ∧
      (c + 58 * CGRowArithmetic.buyer w) % 576 = 230 ∧
      (c + 59 * CGRowArithmetic.buyer w) % 576 = 312 ∧
      (c + 60 * CGRowArithmetic.buyer w) % 576 = 394 ∧
      (c + 61 * CGRowArithmetic.buyer w) % 576 = 476 ∧
      (c + 62 * CGRowArithmetic.buyer w) % 576 = 558 ∧
      (c + 63 * CGRowArithmetic.buyer w) % 576 = 64 ∧
      (c + 64 * CGRowArithmetic.buyer w) % 576 = 146 ∧
      (c + 65 * CGRowArithmetic.buyer w) % 576 = 228 ∧
      (c + 66 * CGRowArithmetic.buyer w) % 576 = 310 ∧
      (c + 67 * CGRowArithmetic.buyer w) % 576 = 392 ∧
      (c + 68 * CGRowArithmetic.buyer w) % 576 = 474 ∧
      (c + 69 * CGRowArithmetic.buyer w) % 576 = 556 ∧
      (c + 70 * CGRowArithmetic.buyer w) % 576 = 62 ∧
      (c + 71 * CGRowArithmetic.buyer w) % 576 = 144 ∧
      (c + 72 * CGRowArithmetic.buyer w) % 576 = 226 ∧
      (c + 73 * CGRowArithmetic.buyer w) % 576 = 308 ∧
      (c + 74 * CGRowArithmetic.buyer w) % 576 = 390 ∧
      (c + 75 * CGRowArithmetic.buyer w) % 576 = 472 ∧
      (c + 76 * CGRowArithmetic.buyer w) % 576 = 554 ∧
      (c + 77 * CGRowArithmetic.buyer w) % 576 = 60 ∧
      (c + 78 * CGRowArithmetic.buyer w) % 576 = 142 ∧
      (c + 79 * CGRowArithmetic.buyer w) % 576 = 224 ∧
      (c + 80 * CGRowArithmetic.buyer w) % 576 = 306 ∧
      (c + 81 * CGRowArithmetic.buyer w) % 576 = 388 ∧
      (c + 82 * CGRowArithmetic.buyer w) % 576 = 470 ∧
      (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_signature_iff
        hit).1 h
    have hlin := sevenRow_c_add_eighty_three_buyer_mod_576 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hlin⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142⟩
theorem collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_signature_iff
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
      c % 96 = 82 ∧
      CGRowArithmetic.buyer w % 96 = 82 ∧
      c % 192 = 82 ∧
      CGRowArithmetic.buyer w % 192 = 82 ∧
      c % 288 = 82 ∧
      CGRowArithmetic.buyer w % 288 = 82 ∧
      c % 144 = 82 ∧
      CGRowArithmetic.buyer w % 144 = 82 ∧
      c % 72 = 10 ∧
      CGRowArithmetic.buyer w % 72 = 10 ∧
      c % 36 = 10 ∧
      CGRowArithmetic.buyer w % 36 = 10 ∧
      c % 18 = 10 ∧
      CGRowArithmetic.buyer w % 18 = 10 ∧
      CGRowArithmetic.buyer w % 9 = 1 ∧
      (c - CGRowArithmetic.buyer w) % 576 = 0 ∧
      (c + CGRowArithmetic.buyer w) % 576 = 164 ∧
      (c * CGRowArithmetic.buyer w) % 576 = 388 ∧
      (c + 2 * CGRowArithmetic.buyer w) % 576 = 246 ∧
      (c + 3 * CGRowArithmetic.buyer w) % 576 = 328 ∧
      (c + 4 * CGRowArithmetic.buyer w) % 576 = 410 ∧
      (c + 5 * CGRowArithmetic.buyer w) % 576 = 492 ∧
      (c + 6 * CGRowArithmetic.buyer w) % 576 = 574 ∧
      (c + 7 * CGRowArithmetic.buyer w) % 576 = 80 ∧
      (c + 8 * CGRowArithmetic.buyer w) % 576 = 162 ∧
      (c + 9 * CGRowArithmetic.buyer w) % 576 = 244 ∧
      (c + 10 * CGRowArithmetic.buyer w) % 576 = 326 ∧
      (c + 11 * CGRowArithmetic.buyer w) % 576 = 408 ∧
      (c + 12 * CGRowArithmetic.buyer w) % 576 = 490 ∧
      (c + 13 * CGRowArithmetic.buyer w) % 576 = 572 ∧
      (c + 14 * CGRowArithmetic.buyer w) % 576 = 78 ∧
      (c + 15 * CGRowArithmetic.buyer w) % 576 = 160 ∧
      (c + 16 * CGRowArithmetic.buyer w) % 576 = 242 ∧
      (c + 17 * CGRowArithmetic.buyer w) % 576 = 324 ∧
      (c + 18 * CGRowArithmetic.buyer w) % 576 = 406 ∧
      (c + 19 * CGRowArithmetic.buyer w) % 576 = 488 ∧
      (c + 20 * CGRowArithmetic.buyer w) % 576 = 570 ∧
      (c + 21 * CGRowArithmetic.buyer w) % 576 = 76 ∧
      (c + 22 * CGRowArithmetic.buyer w) % 576 = 158 ∧
      (c + 23 * CGRowArithmetic.buyer w) % 576 = 240 ∧
      (c + 24 * CGRowArithmetic.buyer w) % 576 = 322 ∧
      (c + 25 * CGRowArithmetic.buyer w) % 576 = 404 ∧
      (c + 26 * CGRowArithmetic.buyer w) % 576 = 486 ∧
      (c + 27 * CGRowArithmetic.buyer w) % 576 = 568 ∧
      (c + 28 * CGRowArithmetic.buyer w) % 576 = 74 ∧
      (c + 29 * CGRowArithmetic.buyer w) % 576 = 156 ∧
      (c + 30 * CGRowArithmetic.buyer w) % 576 = 238 ∧
      (c + 31 * CGRowArithmetic.buyer w) % 576 = 320 ∧
      (c + 32 * CGRowArithmetic.buyer w) % 576 = 402 ∧
      (c + 33 * CGRowArithmetic.buyer w) % 576 = 484 ∧
      (c + 34 * CGRowArithmetic.buyer w) % 576 = 566 ∧
      (c + 35 * CGRowArithmetic.buyer w) % 576 = 72 ∧
      (c + 36 * CGRowArithmetic.buyer w) % 576 = 154 ∧
      (c + 37 * CGRowArithmetic.buyer w) % 576 = 236 ∧
      (c + 38 * CGRowArithmetic.buyer w) % 576 = 318 ∧
      (c + 39 * CGRowArithmetic.buyer w) % 576 = 400 ∧
      (c + 40 * CGRowArithmetic.buyer w) % 576 = 482 ∧
      (c + 41 * CGRowArithmetic.buyer w) % 576 = 564 ∧
      (c + 42 * CGRowArithmetic.buyer w) % 576 = 70 ∧
      (c + 43 * CGRowArithmetic.buyer w) % 576 = 152 ∧
      (c + 44 * CGRowArithmetic.buyer w) % 576 = 234 ∧
      (c + 45 * CGRowArithmetic.buyer w) % 576 = 316 ∧
      (c + 46 * CGRowArithmetic.buyer w) % 576 = 398 ∧
      (c + 47 * CGRowArithmetic.buyer w) % 576 = 480 ∧
      (c + 48 * CGRowArithmetic.buyer w) % 576 = 562 ∧
      (c + 49 * CGRowArithmetic.buyer w) % 576 = 68 ∧
      (c + 50 * CGRowArithmetic.buyer w) % 576 = 150 ∧
      (c + 51 * CGRowArithmetic.buyer w) % 576 = 232 ∧
      (c + 52 * CGRowArithmetic.buyer w) % 576 = 314 ∧
      (c + 53 * CGRowArithmetic.buyer w) % 576 = 396 ∧
      (c + 54 * CGRowArithmetic.buyer w) % 576 = 478 ∧
      (c + 55 * CGRowArithmetic.buyer w) % 576 = 560 ∧
      (c + 56 * CGRowArithmetic.buyer w) % 576 = 66 ∧
      (c + 57 * CGRowArithmetic.buyer w) % 576 = 148 ∧
      (c + 58 * CGRowArithmetic.buyer w) % 576 = 230 ∧
      (c + 59 * CGRowArithmetic.buyer w) % 576 = 312 ∧
      (c + 60 * CGRowArithmetic.buyer w) % 576 = 394 ∧
      (c + 61 * CGRowArithmetic.buyer w) % 576 = 476 ∧
      (c + 62 * CGRowArithmetic.buyer w) % 576 = 558 ∧
      (c + 63 * CGRowArithmetic.buyer w) % 576 = 64 ∧
      (c + 64 * CGRowArithmetic.buyer w) % 576 = 146 ∧
      (c + 65 * CGRowArithmetic.buyer w) % 576 = 228 ∧
      (c + 66 * CGRowArithmetic.buyer w) % 576 = 310 ∧
      (c + 67 * CGRowArithmetic.buyer w) % 576 = 392 ∧
      (c + 68 * CGRowArithmetic.buyer w) % 576 = 474 ∧
      (c + 69 * CGRowArithmetic.buyer w) % 576 = 556 ∧
      (c + 70 * CGRowArithmetic.buyer w) % 576 = 62 ∧
      (c + 71 * CGRowArithmetic.buyer w) % 576 = 144 ∧
      (c + 72 * CGRowArithmetic.buyer w) % 576 = 226 ∧
      (c + 73 * CGRowArithmetic.buyer w) % 576 = 308 ∧
      (c + 74 * CGRowArithmetic.buyer w) % 576 = 390 ∧
      (c + 75 * CGRowArithmetic.buyer w) % 576 = 472 ∧
      (c + 76 * CGRowArithmetic.buyer w) % 576 = 554 ∧
      (c + 77 * CGRowArithmetic.buyer w) % 576 = 60 ∧
      (c + 78 * CGRowArithmetic.buyer w) % 576 = 142 ∧
      (c + 79 * CGRowArithmetic.buyer w) % 576 = 224 ∧
      (c + 80 * CGRowArithmetic.buyer w) % 576 = 306 ∧
      (c + 81 * CGRowArithmetic.buyer w) % 576 = 388 ∧
      (c + 82 * CGRowArithmetic.buyer w) % 576 = 470 ∧
      (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_signature_iff
        hit).1 h
    have hlin := sevenRow_c_add_eighty_three_buyer_mod_576 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hlin⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142⟩
theorem residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_signature_iff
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
      c % 96 = 82 ∧
      CGRowArithmetic.buyer w % 96 = 82 ∧
      c % 192 = 82 ∧
      CGRowArithmetic.buyer w % 192 = 82 ∧
      c % 288 = 82 ∧
      CGRowArithmetic.buyer w % 288 = 82 ∧
      c % 144 = 82 ∧
      CGRowArithmetic.buyer w % 144 = 82 ∧
      c % 72 = 10 ∧
      CGRowArithmetic.buyer w % 72 = 10 ∧
      c % 36 = 10 ∧
      CGRowArithmetic.buyer w % 36 = 10 ∧
      c % 18 = 10 ∧
      CGRowArithmetic.buyer w % 18 = 10 ∧
      CGRowArithmetic.buyer w % 9 = 1 ∧
      (c - CGRowArithmetic.buyer w) % 576 = 0 ∧
      (c + CGRowArithmetic.buyer w) % 576 = 164 ∧
      (c * CGRowArithmetic.buyer w) % 576 = 388 ∧
      (c + 2 * CGRowArithmetic.buyer w) % 576 = 246 ∧
      (c + 3 * CGRowArithmetic.buyer w) % 576 = 328 ∧
      (c + 4 * CGRowArithmetic.buyer w) % 576 = 410 ∧
      (c + 5 * CGRowArithmetic.buyer w) % 576 = 492 ∧
      (c + 6 * CGRowArithmetic.buyer w) % 576 = 574 ∧
      (c + 7 * CGRowArithmetic.buyer w) % 576 = 80 ∧
      (c + 8 * CGRowArithmetic.buyer w) % 576 = 162 ∧
      (c + 9 * CGRowArithmetic.buyer w) % 576 = 244 ∧
      (c + 10 * CGRowArithmetic.buyer w) % 576 = 326 ∧
      (c + 11 * CGRowArithmetic.buyer w) % 576 = 408 ∧
      (c + 12 * CGRowArithmetic.buyer w) % 576 = 490 ∧
      (c + 13 * CGRowArithmetic.buyer w) % 576 = 572 ∧
      (c + 14 * CGRowArithmetic.buyer w) % 576 = 78 ∧
      (c + 15 * CGRowArithmetic.buyer w) % 576 = 160 ∧
      (c + 16 * CGRowArithmetic.buyer w) % 576 = 242 ∧
      (c + 17 * CGRowArithmetic.buyer w) % 576 = 324 ∧
      (c + 18 * CGRowArithmetic.buyer w) % 576 = 406 ∧
      (c + 19 * CGRowArithmetic.buyer w) % 576 = 488 ∧
      (c + 20 * CGRowArithmetic.buyer w) % 576 = 570 ∧
      (c + 21 * CGRowArithmetic.buyer w) % 576 = 76 ∧
      (c + 22 * CGRowArithmetic.buyer w) % 576 = 158 ∧
      (c + 23 * CGRowArithmetic.buyer w) % 576 = 240 ∧
      (c + 24 * CGRowArithmetic.buyer w) % 576 = 322 ∧
      (c + 25 * CGRowArithmetic.buyer w) % 576 = 404 ∧
      (c + 26 * CGRowArithmetic.buyer w) % 576 = 486 ∧
      (c + 27 * CGRowArithmetic.buyer w) % 576 = 568 ∧
      (c + 28 * CGRowArithmetic.buyer w) % 576 = 74 ∧
      (c + 29 * CGRowArithmetic.buyer w) % 576 = 156 ∧
      (c + 30 * CGRowArithmetic.buyer w) % 576 = 238 ∧
      (c + 31 * CGRowArithmetic.buyer w) % 576 = 320 ∧
      (c + 32 * CGRowArithmetic.buyer w) % 576 = 402 ∧
      (c + 33 * CGRowArithmetic.buyer w) % 576 = 484 ∧
      (c + 34 * CGRowArithmetic.buyer w) % 576 = 566 ∧
      (c + 35 * CGRowArithmetic.buyer w) % 576 = 72 ∧
      (c + 36 * CGRowArithmetic.buyer w) % 576 = 154 ∧
      (c + 37 * CGRowArithmetic.buyer w) % 576 = 236 ∧
      (c + 38 * CGRowArithmetic.buyer w) % 576 = 318 ∧
      (c + 39 * CGRowArithmetic.buyer w) % 576 = 400 ∧
      (c + 40 * CGRowArithmetic.buyer w) % 576 = 482 ∧
      (c + 41 * CGRowArithmetic.buyer w) % 576 = 564 ∧
      (c + 42 * CGRowArithmetic.buyer w) % 576 = 70 ∧
      (c + 43 * CGRowArithmetic.buyer w) % 576 = 152 ∧
      (c + 44 * CGRowArithmetic.buyer w) % 576 = 234 ∧
      (c + 45 * CGRowArithmetic.buyer w) % 576 = 316 ∧
      (c + 46 * CGRowArithmetic.buyer w) % 576 = 398 ∧
      (c + 47 * CGRowArithmetic.buyer w) % 576 = 480 ∧
      (c + 48 * CGRowArithmetic.buyer w) % 576 = 562 ∧
      (c + 49 * CGRowArithmetic.buyer w) % 576 = 68 ∧
      (c + 50 * CGRowArithmetic.buyer w) % 576 = 150 ∧
      (c + 51 * CGRowArithmetic.buyer w) % 576 = 232 ∧
      (c + 52 * CGRowArithmetic.buyer w) % 576 = 314 ∧
      (c + 53 * CGRowArithmetic.buyer w) % 576 = 396 ∧
      (c + 54 * CGRowArithmetic.buyer w) % 576 = 478 ∧
      (c + 55 * CGRowArithmetic.buyer w) % 576 = 560 ∧
      (c + 56 * CGRowArithmetic.buyer w) % 576 = 66 ∧
      (c + 57 * CGRowArithmetic.buyer w) % 576 = 148 ∧
      (c + 58 * CGRowArithmetic.buyer w) % 576 = 230 ∧
      (c + 59 * CGRowArithmetic.buyer w) % 576 = 312 ∧
      (c + 60 * CGRowArithmetic.buyer w) % 576 = 394 ∧
      (c + 61 * CGRowArithmetic.buyer w) % 576 = 476 ∧
      (c + 62 * CGRowArithmetic.buyer w) % 576 = 558 ∧
      (c + 63 * CGRowArithmetic.buyer w) % 576 = 64 ∧
      (c + 64 * CGRowArithmetic.buyer w) % 576 = 146 ∧
      (c + 65 * CGRowArithmetic.buyer w) % 576 = 228 ∧
      (c + 66 * CGRowArithmetic.buyer w) % 576 = 310 ∧
      (c + 67 * CGRowArithmetic.buyer w) % 576 = 392 ∧
      (c + 68 * CGRowArithmetic.buyer w) % 576 = 474 ∧
      (c + 69 * CGRowArithmetic.buyer w) % 576 = 556 ∧
      (c + 70 * CGRowArithmetic.buyer w) % 576 = 62 ∧
      (c + 71 * CGRowArithmetic.buyer w) % 576 = 144 ∧
      (c + 72 * CGRowArithmetic.buyer w) % 576 = 226 ∧
      (c + 73 * CGRowArithmetic.buyer w) % 576 = 308 ∧
      (c + 74 * CGRowArithmetic.buyer w) % 576 = 390 ∧
      (c + 75 * CGRowArithmetic.buyer w) % 576 = 472 ∧
      (c + 76 * CGRowArithmetic.buyer w) % 576 = 554 ∧
      (c + 77 * CGRowArithmetic.buyer w) % 576 = 60 ∧
      (c + 78 * CGRowArithmetic.buyer w) % 576 = 142 ∧
      (c + 79 * CGRowArithmetic.buyer w) % 576 = 224 ∧
      (c + 80 * CGRowArithmetic.buyer w) % 576 = 306 ∧
      (c + 81 * CGRowArithmetic.buyer w) % 576 = 388 ∧
      (c + 82 * CGRowArithmetic.buyer w) % 576 = 470 ∧
      (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_signature_iff
        hit).1 h
    have hlin := sevenRow_c_add_eighty_three_buyer_mod_576 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hlin⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142⟩
theorem residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_signature_iff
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
      c % 96 = 82 ∧
      CGRowArithmetic.buyer w % 96 = 82 ∧
      c % 192 = 82 ∧
      CGRowArithmetic.buyer w % 192 = 82 ∧
      c % 288 = 82 ∧
      CGRowArithmetic.buyer w % 288 = 82 ∧
      c % 144 = 82 ∧
      CGRowArithmetic.buyer w % 144 = 82 ∧
      c % 72 = 10 ∧
      CGRowArithmetic.buyer w % 72 = 10 ∧
      c % 36 = 10 ∧
      CGRowArithmetic.buyer w % 36 = 10 ∧
      c % 18 = 10 ∧
      CGRowArithmetic.buyer w % 18 = 10 ∧
      CGRowArithmetic.buyer w % 9 = 1 ∧
      (c - CGRowArithmetic.buyer w) % 576 = 0 ∧
      (c + CGRowArithmetic.buyer w) % 576 = 164 ∧
      (c * CGRowArithmetic.buyer w) % 576 = 388 ∧
      (c + 2 * CGRowArithmetic.buyer w) % 576 = 246 ∧
      (c + 3 * CGRowArithmetic.buyer w) % 576 = 328 ∧
      (c + 4 * CGRowArithmetic.buyer w) % 576 = 410 ∧
      (c + 5 * CGRowArithmetic.buyer w) % 576 = 492 ∧
      (c + 6 * CGRowArithmetic.buyer w) % 576 = 574 ∧
      (c + 7 * CGRowArithmetic.buyer w) % 576 = 80 ∧
      (c + 8 * CGRowArithmetic.buyer w) % 576 = 162 ∧
      (c + 9 * CGRowArithmetic.buyer w) % 576 = 244 ∧
      (c + 10 * CGRowArithmetic.buyer w) % 576 = 326 ∧
      (c + 11 * CGRowArithmetic.buyer w) % 576 = 408 ∧
      (c + 12 * CGRowArithmetic.buyer w) % 576 = 490 ∧
      (c + 13 * CGRowArithmetic.buyer w) % 576 = 572 ∧
      (c + 14 * CGRowArithmetic.buyer w) % 576 = 78 ∧
      (c + 15 * CGRowArithmetic.buyer w) % 576 = 160 ∧
      (c + 16 * CGRowArithmetic.buyer w) % 576 = 242 ∧
      (c + 17 * CGRowArithmetic.buyer w) % 576 = 324 ∧
      (c + 18 * CGRowArithmetic.buyer w) % 576 = 406 ∧
      (c + 19 * CGRowArithmetic.buyer w) % 576 = 488 ∧
      (c + 20 * CGRowArithmetic.buyer w) % 576 = 570 ∧
      (c + 21 * CGRowArithmetic.buyer w) % 576 = 76 ∧
      (c + 22 * CGRowArithmetic.buyer w) % 576 = 158 ∧
      (c + 23 * CGRowArithmetic.buyer w) % 576 = 240 ∧
      (c + 24 * CGRowArithmetic.buyer w) % 576 = 322 ∧
      (c + 25 * CGRowArithmetic.buyer w) % 576 = 404 ∧
      (c + 26 * CGRowArithmetic.buyer w) % 576 = 486 ∧
      (c + 27 * CGRowArithmetic.buyer w) % 576 = 568 ∧
      (c + 28 * CGRowArithmetic.buyer w) % 576 = 74 ∧
      (c + 29 * CGRowArithmetic.buyer w) % 576 = 156 ∧
      (c + 30 * CGRowArithmetic.buyer w) % 576 = 238 ∧
      (c + 31 * CGRowArithmetic.buyer w) % 576 = 320 ∧
      (c + 32 * CGRowArithmetic.buyer w) % 576 = 402 ∧
      (c + 33 * CGRowArithmetic.buyer w) % 576 = 484 ∧
      (c + 34 * CGRowArithmetic.buyer w) % 576 = 566 ∧
      (c + 35 * CGRowArithmetic.buyer w) % 576 = 72 ∧
      (c + 36 * CGRowArithmetic.buyer w) % 576 = 154 ∧
      (c + 37 * CGRowArithmetic.buyer w) % 576 = 236 ∧
      (c + 38 * CGRowArithmetic.buyer w) % 576 = 318 ∧
      (c + 39 * CGRowArithmetic.buyer w) % 576 = 400 ∧
      (c + 40 * CGRowArithmetic.buyer w) % 576 = 482 ∧
      (c + 41 * CGRowArithmetic.buyer w) % 576 = 564 ∧
      (c + 42 * CGRowArithmetic.buyer w) % 576 = 70 ∧
      (c + 43 * CGRowArithmetic.buyer w) % 576 = 152 ∧
      (c + 44 * CGRowArithmetic.buyer w) % 576 = 234 ∧
      (c + 45 * CGRowArithmetic.buyer w) % 576 = 316 ∧
      (c + 46 * CGRowArithmetic.buyer w) % 576 = 398 ∧
      (c + 47 * CGRowArithmetic.buyer w) % 576 = 480 ∧
      (c + 48 * CGRowArithmetic.buyer w) % 576 = 562 ∧
      (c + 49 * CGRowArithmetic.buyer w) % 576 = 68 ∧
      (c + 50 * CGRowArithmetic.buyer w) % 576 = 150 ∧
      (c + 51 * CGRowArithmetic.buyer w) % 576 = 232 ∧
      (c + 52 * CGRowArithmetic.buyer w) % 576 = 314 ∧
      (c + 53 * CGRowArithmetic.buyer w) % 576 = 396 ∧
      (c + 54 * CGRowArithmetic.buyer w) % 576 = 478 ∧
      (c + 55 * CGRowArithmetic.buyer w) % 576 = 560 ∧
      (c + 56 * CGRowArithmetic.buyer w) % 576 = 66 ∧
      (c + 57 * CGRowArithmetic.buyer w) % 576 = 148 ∧
      (c + 58 * CGRowArithmetic.buyer w) % 576 = 230 ∧
      (c + 59 * CGRowArithmetic.buyer w) % 576 = 312 ∧
      (c + 60 * CGRowArithmetic.buyer w) % 576 = 394 ∧
      (c + 61 * CGRowArithmetic.buyer w) % 576 = 476 ∧
      (c + 62 * CGRowArithmetic.buyer w) % 576 = 558 ∧
      (c + 63 * CGRowArithmetic.buyer w) % 576 = 64 ∧
      (c + 64 * CGRowArithmetic.buyer w) % 576 = 146 ∧
      (c + 65 * CGRowArithmetic.buyer w) % 576 = 228 ∧
      (c + 66 * CGRowArithmetic.buyer w) % 576 = 310 ∧
      (c + 67 * CGRowArithmetic.buyer w) % 576 = 392 ∧
      (c + 68 * CGRowArithmetic.buyer w) % 576 = 474 ∧
      (c + 69 * CGRowArithmetic.buyer w) % 576 = 556 ∧
      (c + 70 * CGRowArithmetic.buyer w) % 576 = 62 ∧
      (c + 71 * CGRowArithmetic.buyer w) % 576 = 144 ∧
      (c + 72 * CGRowArithmetic.buyer w) % 576 = 226 ∧
      (c + 73 * CGRowArithmetic.buyer w) % 576 = 308 ∧
      (c + 74 * CGRowArithmetic.buyer w) % 576 = 390 ∧
      (c + 75 * CGRowArithmetic.buyer w) % 576 = 472 ∧
      (c + 76 * CGRowArithmetic.buyer w) % 576 = 554 ∧
      (c + 77 * CGRowArithmetic.buyer w) % 576 = 60 ∧
      (c + 78 * CGRowArithmetic.buyer w) % 576 = 142 ∧
      (c + 79 * CGRowArithmetic.buyer w) % 576 = 224 ∧
      (c + 80 * CGRowArithmetic.buyer w) % 576 = 306 ∧
      (c + 81 * CGRowArithmetic.buyer w) % 576 = 388 ∧
      (c + 82 * CGRowArithmetic.buyer w) % 576 = 470 ∧
      (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_signature_iff
        hit).1 h
    have hlin := sevenRow_c_add_eighty_three_buyer_mod_576 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hlin⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142⟩
theorem residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_signature_iff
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
      c % 96 = 82 ∧
      CGRowArithmetic.buyer w % 96 = 82 ∧
      c % 192 = 82 ∧
      CGRowArithmetic.buyer w % 192 = 82 ∧
      c % 288 = 82 ∧
      CGRowArithmetic.buyer w % 288 = 82 ∧
      c % 144 = 82 ∧
      CGRowArithmetic.buyer w % 144 = 82 ∧
      c % 72 = 10 ∧
      CGRowArithmetic.buyer w % 72 = 10 ∧
      c % 36 = 10 ∧
      CGRowArithmetic.buyer w % 36 = 10 ∧
      c % 18 = 10 ∧
      CGRowArithmetic.buyer w % 18 = 10 ∧
      CGRowArithmetic.buyer w % 9 = 1 ∧
      (c - CGRowArithmetic.buyer w) % 576 = 0 ∧
      (c + CGRowArithmetic.buyer w) % 576 = 164 ∧
      (c * CGRowArithmetic.buyer w) % 576 = 388 ∧
      (c + 2 * CGRowArithmetic.buyer w) % 576 = 246 ∧
      (c + 3 * CGRowArithmetic.buyer w) % 576 = 328 ∧
      (c + 4 * CGRowArithmetic.buyer w) % 576 = 410 ∧
      (c + 5 * CGRowArithmetic.buyer w) % 576 = 492 ∧
      (c + 6 * CGRowArithmetic.buyer w) % 576 = 574 ∧
      (c + 7 * CGRowArithmetic.buyer w) % 576 = 80 ∧
      (c + 8 * CGRowArithmetic.buyer w) % 576 = 162 ∧
      (c + 9 * CGRowArithmetic.buyer w) % 576 = 244 ∧
      (c + 10 * CGRowArithmetic.buyer w) % 576 = 326 ∧
      (c + 11 * CGRowArithmetic.buyer w) % 576 = 408 ∧
      (c + 12 * CGRowArithmetic.buyer w) % 576 = 490 ∧
      (c + 13 * CGRowArithmetic.buyer w) % 576 = 572 ∧
      (c + 14 * CGRowArithmetic.buyer w) % 576 = 78 ∧
      (c + 15 * CGRowArithmetic.buyer w) % 576 = 160 ∧
      (c + 16 * CGRowArithmetic.buyer w) % 576 = 242 ∧
      (c + 17 * CGRowArithmetic.buyer w) % 576 = 324 ∧
      (c + 18 * CGRowArithmetic.buyer w) % 576 = 406 ∧
      (c + 19 * CGRowArithmetic.buyer w) % 576 = 488 ∧
      (c + 20 * CGRowArithmetic.buyer w) % 576 = 570 ∧
      (c + 21 * CGRowArithmetic.buyer w) % 576 = 76 ∧
      (c + 22 * CGRowArithmetic.buyer w) % 576 = 158 ∧
      (c + 23 * CGRowArithmetic.buyer w) % 576 = 240 ∧
      (c + 24 * CGRowArithmetic.buyer w) % 576 = 322 ∧
      (c + 25 * CGRowArithmetic.buyer w) % 576 = 404 ∧
      (c + 26 * CGRowArithmetic.buyer w) % 576 = 486 ∧
      (c + 27 * CGRowArithmetic.buyer w) % 576 = 568 ∧
      (c + 28 * CGRowArithmetic.buyer w) % 576 = 74 ∧
      (c + 29 * CGRowArithmetic.buyer w) % 576 = 156 ∧
      (c + 30 * CGRowArithmetic.buyer w) % 576 = 238 ∧
      (c + 31 * CGRowArithmetic.buyer w) % 576 = 320 ∧
      (c + 32 * CGRowArithmetic.buyer w) % 576 = 402 ∧
      (c + 33 * CGRowArithmetic.buyer w) % 576 = 484 ∧
      (c + 34 * CGRowArithmetic.buyer w) % 576 = 566 ∧
      (c + 35 * CGRowArithmetic.buyer w) % 576 = 72 ∧
      (c + 36 * CGRowArithmetic.buyer w) % 576 = 154 ∧
      (c + 37 * CGRowArithmetic.buyer w) % 576 = 236 ∧
      (c + 38 * CGRowArithmetic.buyer w) % 576 = 318 ∧
      (c + 39 * CGRowArithmetic.buyer w) % 576 = 400 ∧
      (c + 40 * CGRowArithmetic.buyer w) % 576 = 482 ∧
      (c + 41 * CGRowArithmetic.buyer w) % 576 = 564 ∧
      (c + 42 * CGRowArithmetic.buyer w) % 576 = 70 ∧
      (c + 43 * CGRowArithmetic.buyer w) % 576 = 152 ∧
      (c + 44 * CGRowArithmetic.buyer w) % 576 = 234 ∧
      (c + 45 * CGRowArithmetic.buyer w) % 576 = 316 ∧
      (c + 46 * CGRowArithmetic.buyer w) % 576 = 398 ∧
      (c + 47 * CGRowArithmetic.buyer w) % 576 = 480 ∧
      (c + 48 * CGRowArithmetic.buyer w) % 576 = 562 ∧
      (c + 49 * CGRowArithmetic.buyer w) % 576 = 68 ∧
      (c + 50 * CGRowArithmetic.buyer w) % 576 = 150 ∧
      (c + 51 * CGRowArithmetic.buyer w) % 576 = 232 ∧
      (c + 52 * CGRowArithmetic.buyer w) % 576 = 314 ∧
      (c + 53 * CGRowArithmetic.buyer w) % 576 = 396 ∧
      (c + 54 * CGRowArithmetic.buyer w) % 576 = 478 ∧
      (c + 55 * CGRowArithmetic.buyer w) % 576 = 560 ∧
      (c + 56 * CGRowArithmetic.buyer w) % 576 = 66 ∧
      (c + 57 * CGRowArithmetic.buyer w) % 576 = 148 ∧
      (c + 58 * CGRowArithmetic.buyer w) % 576 = 230 ∧
      (c + 59 * CGRowArithmetic.buyer w) % 576 = 312 ∧
      (c + 60 * CGRowArithmetic.buyer w) % 576 = 394 ∧
      (c + 61 * CGRowArithmetic.buyer w) % 576 = 476 ∧
      (c + 62 * CGRowArithmetic.buyer w) % 576 = 558 ∧
      (c + 63 * CGRowArithmetic.buyer w) % 576 = 64 ∧
      (c + 64 * CGRowArithmetic.buyer w) % 576 = 146 ∧
      (c + 65 * CGRowArithmetic.buyer w) % 576 = 228 ∧
      (c + 66 * CGRowArithmetic.buyer w) % 576 = 310 ∧
      (c + 67 * CGRowArithmetic.buyer w) % 576 = 392 ∧
      (c + 68 * CGRowArithmetic.buyer w) % 576 = 474 ∧
      (c + 69 * CGRowArithmetic.buyer w) % 576 = 556 ∧
      (c + 70 * CGRowArithmetic.buyer w) % 576 = 62 ∧
      (c + 71 * CGRowArithmetic.buyer w) % 576 = 144 ∧
      (c + 72 * CGRowArithmetic.buyer w) % 576 = 226 ∧
      (c + 73 * CGRowArithmetic.buyer w) % 576 = 308 ∧
      (c + 74 * CGRowArithmetic.buyer w) % 576 = 390 ∧
      (c + 75 * CGRowArithmetic.buyer w) % 576 = 472 ∧
      (c + 76 * CGRowArithmetic.buyer w) % 576 = 554 ∧
      (c + 77 * CGRowArithmetic.buyer w) % 576 = 60 ∧
      (c + 78 * CGRowArithmetic.buyer w) % 576 = 142 ∧
      (c + 79 * CGRowArithmetic.buyer w) % 576 = 224 ∧
      (c + 80 * CGRowArithmetic.buyer w) % 576 = 306 ∧
      (c + 81 * CGRowArithmetic.buyer w) % 576 = 388 ∧
      (c + 82 * CGRowArithmetic.buyer w) % 576 = 470 ∧
      (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_signature_iff
        hit).1 h
    have hlin := sevenRow_c_add_eighty_three_buyer_mod_576 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hlin⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142⟩
theorem residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_signature_iff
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
      c % 96 = 82 ∧
      CGRowArithmetic.buyer w % 96 = 82 ∧
      c % 192 = 82 ∧
      CGRowArithmetic.buyer w % 192 = 82 ∧
      c % 288 = 82 ∧
      CGRowArithmetic.buyer w % 288 = 82 ∧
      c % 144 = 82 ∧
      CGRowArithmetic.buyer w % 144 = 82 ∧
      c % 72 = 10 ∧
      CGRowArithmetic.buyer w % 72 = 10 ∧
      c % 36 = 10 ∧
      CGRowArithmetic.buyer w % 36 = 10 ∧
      c % 18 = 10 ∧
      CGRowArithmetic.buyer w % 18 = 10 ∧
      CGRowArithmetic.buyer w % 9 = 1 ∧
      (c - CGRowArithmetic.buyer w) % 576 = 0 ∧
      (c + CGRowArithmetic.buyer w) % 576 = 164 ∧
      (c * CGRowArithmetic.buyer w) % 576 = 388 ∧
      (c + 2 * CGRowArithmetic.buyer w) % 576 = 246 ∧
      (c + 3 * CGRowArithmetic.buyer w) % 576 = 328 ∧
      (c + 4 * CGRowArithmetic.buyer w) % 576 = 410 ∧
      (c + 5 * CGRowArithmetic.buyer w) % 576 = 492 ∧
      (c + 6 * CGRowArithmetic.buyer w) % 576 = 574 ∧
      (c + 7 * CGRowArithmetic.buyer w) % 576 = 80 ∧
      (c + 8 * CGRowArithmetic.buyer w) % 576 = 162 ∧
      (c + 9 * CGRowArithmetic.buyer w) % 576 = 244 ∧
      (c + 10 * CGRowArithmetic.buyer w) % 576 = 326 ∧
      (c + 11 * CGRowArithmetic.buyer w) % 576 = 408 ∧
      (c + 12 * CGRowArithmetic.buyer w) % 576 = 490 ∧
      (c + 13 * CGRowArithmetic.buyer w) % 576 = 572 ∧
      (c + 14 * CGRowArithmetic.buyer w) % 576 = 78 ∧
      (c + 15 * CGRowArithmetic.buyer w) % 576 = 160 ∧
      (c + 16 * CGRowArithmetic.buyer w) % 576 = 242 ∧
      (c + 17 * CGRowArithmetic.buyer w) % 576 = 324 ∧
      (c + 18 * CGRowArithmetic.buyer w) % 576 = 406 ∧
      (c + 19 * CGRowArithmetic.buyer w) % 576 = 488 ∧
      (c + 20 * CGRowArithmetic.buyer w) % 576 = 570 ∧
      (c + 21 * CGRowArithmetic.buyer w) % 576 = 76 ∧
      (c + 22 * CGRowArithmetic.buyer w) % 576 = 158 ∧
      (c + 23 * CGRowArithmetic.buyer w) % 576 = 240 ∧
      (c + 24 * CGRowArithmetic.buyer w) % 576 = 322 ∧
      (c + 25 * CGRowArithmetic.buyer w) % 576 = 404 ∧
      (c + 26 * CGRowArithmetic.buyer w) % 576 = 486 ∧
      (c + 27 * CGRowArithmetic.buyer w) % 576 = 568 ∧
      (c + 28 * CGRowArithmetic.buyer w) % 576 = 74 ∧
      (c + 29 * CGRowArithmetic.buyer w) % 576 = 156 ∧
      (c + 30 * CGRowArithmetic.buyer w) % 576 = 238 ∧
      (c + 31 * CGRowArithmetic.buyer w) % 576 = 320 ∧
      (c + 32 * CGRowArithmetic.buyer w) % 576 = 402 ∧
      (c + 33 * CGRowArithmetic.buyer w) % 576 = 484 ∧
      (c + 34 * CGRowArithmetic.buyer w) % 576 = 566 ∧
      (c + 35 * CGRowArithmetic.buyer w) % 576 = 72 ∧
      (c + 36 * CGRowArithmetic.buyer w) % 576 = 154 ∧
      (c + 37 * CGRowArithmetic.buyer w) % 576 = 236 ∧
      (c + 38 * CGRowArithmetic.buyer w) % 576 = 318 ∧
      (c + 39 * CGRowArithmetic.buyer w) % 576 = 400 ∧
      (c + 40 * CGRowArithmetic.buyer w) % 576 = 482 ∧
      (c + 41 * CGRowArithmetic.buyer w) % 576 = 564 ∧
      (c + 42 * CGRowArithmetic.buyer w) % 576 = 70 ∧
      (c + 43 * CGRowArithmetic.buyer w) % 576 = 152 ∧
      (c + 44 * CGRowArithmetic.buyer w) % 576 = 234 ∧
      (c + 45 * CGRowArithmetic.buyer w) % 576 = 316 ∧
      (c + 46 * CGRowArithmetic.buyer w) % 576 = 398 ∧
      (c + 47 * CGRowArithmetic.buyer w) % 576 = 480 ∧
      (c + 48 * CGRowArithmetic.buyer w) % 576 = 562 ∧
      (c + 49 * CGRowArithmetic.buyer w) % 576 = 68 ∧
      (c + 50 * CGRowArithmetic.buyer w) % 576 = 150 ∧
      (c + 51 * CGRowArithmetic.buyer w) % 576 = 232 ∧
      (c + 52 * CGRowArithmetic.buyer w) % 576 = 314 ∧
      (c + 53 * CGRowArithmetic.buyer w) % 576 = 396 ∧
      (c + 54 * CGRowArithmetic.buyer w) % 576 = 478 ∧
      (c + 55 * CGRowArithmetic.buyer w) % 576 = 560 ∧
      (c + 56 * CGRowArithmetic.buyer w) % 576 = 66 ∧
      (c + 57 * CGRowArithmetic.buyer w) % 576 = 148 ∧
      (c + 58 * CGRowArithmetic.buyer w) % 576 = 230 ∧
      (c + 59 * CGRowArithmetic.buyer w) % 576 = 312 ∧
      (c + 60 * CGRowArithmetic.buyer w) % 576 = 394 ∧
      (c + 61 * CGRowArithmetic.buyer w) % 576 = 476 ∧
      (c + 62 * CGRowArithmetic.buyer w) % 576 = 558 ∧
      (c + 63 * CGRowArithmetic.buyer w) % 576 = 64 ∧
      (c + 64 * CGRowArithmetic.buyer w) % 576 = 146 ∧
      (c + 65 * CGRowArithmetic.buyer w) % 576 = 228 ∧
      (c + 66 * CGRowArithmetic.buyer w) % 576 = 310 ∧
      (c + 67 * CGRowArithmetic.buyer w) % 576 = 392 ∧
      (c + 68 * CGRowArithmetic.buyer w) % 576 = 474 ∧
      (c + 69 * CGRowArithmetic.buyer w) % 576 = 556 ∧
      (c + 70 * CGRowArithmetic.buyer w) % 576 = 62 ∧
      (c + 71 * CGRowArithmetic.buyer w) % 576 = 144 ∧
      (c + 72 * CGRowArithmetic.buyer w) % 576 = 226 ∧
      (c + 73 * CGRowArithmetic.buyer w) % 576 = 308 ∧
      (c + 74 * CGRowArithmetic.buyer w) % 576 = 390 ∧
      (c + 75 * CGRowArithmetic.buyer w) % 576 = 472 ∧
      (c + 76 * CGRowArithmetic.buyer w) % 576 = 554 ∧
      (c + 77 * CGRowArithmetic.buyer w) % 576 = 60 ∧
      (c + 78 * CGRowArithmetic.buyer w) % 576 = 142 ∧
      (c + 79 * CGRowArithmetic.buyer w) % 576 = 224 ∧
      (c + 80 * CGRowArithmetic.buyer w) % 576 = 306 ∧
      (c + 81 * CGRowArithmetic.buyer w) % 576 = 388 ∧
      (c + 82 * CGRowArithmetic.buyer w) % 576 = 470 ∧
      (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_signature_iff
        hit).1 h
    have hlin := sevenRow_c_add_eighty_three_buyer_mod_576 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hlin⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142⟩

/-- Collapsed with failure of row-owner Paid is
impossible. -/
theorem collapsed_not_ownerPaid_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧ ¬ RowOwnerPaid c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.collapsed_not_ownerPaid_cPlus82Buyer576Signature_impossible
    hit
theorem ownerPaid_unpaid_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.ownerPaid_unpaid_cPlus82Buyer576Signature_impossible
    hit
theorem not_ownerPaid_not_unpaid_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_ownerPaid_not_unpaid_cPlus82Buyer576Signature_impossible
    hit
theorem not_ownerPaid_not_cheaper_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_ownerPaid_not_cheaper_cPlus82Buyer576Signature_impossible
    hit
theorem not_ownerPaid_not_twoIff_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_ownerPaid_not_twoIff_cPlus82Buyer576Signature_impossible
    hit
theorem not_cheaper_not_quotient_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cheaper_not_quotient_cPlus82Buyer576Signature_impossible
    hit
theorem not_twoIff_quotient_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_twoIff_quotient_cPlus82Buyer576Signature_impossible
    hit
theorem ownerPaid_cheaper_twoIff_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.ownerPaid_cheaper_twoIff_cPlus82Buyer576Signature_impossible
    hit
theorem discounted_not_cheaper_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (Discounted c ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.discounted_not_cheaper_cPlus82Buyer576Signature_impossible
    hit
theorem not_discounted_cheaper_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ Discounted c ∧ weight c < weight (CGRowArithmetic.buyer w)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_discounted_cheaper_cPlus82Buyer576Signature_impossible
    hit
theorem singleIff_not_quotient_not_unpaid_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.singleIff_not_quotient_not_unpaid_cPlus82Buyer576Signature_impossible
    hit
theorem not_singleIff_quotient_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_singleIff_quotient_cPlus82Buyer576Signature_impossible
    hit
theorem not_singleIff_unpaid_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_singleIff_unpaid_cPlus82Buyer576Signature_impossible
    hit
theorem cheaperSingleIff_not_quotient_not_unpaid_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.cheaperSingleIff_not_quotient_not_unpaid_cPlus82Buyer576Signature_impossible
    hit
theorem not_cheaperSingleIff_quotient_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cheaperSingleIff_quotient_cPlus82Buyer576Signature_impossible
    hit
theorem not_cheaperSingleIff_unpaid_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cheaperSingleIff_unpaid_cPlus82Buyer576Signature_impossible
    hit
theorem alien_quotient_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((∃ h, AlienWitnessOwner h c w) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.alien_quotient_cPlus82Buyer576Signature_impossible
    hit
theorem not_alien_not_quotient_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (∃ h, AlienWitnessOwner h c w) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_alien_not_quotient_cPlus82Buyer576Signature_impossible
    hit
theorem witnessUnique_not_quotient_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (WitnessOwnerUnique c ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.witnessUnique_not_quotient_cPlus82Buyer576Signature_impossible
    hit
theorem not_witnessUnique_quotient_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ WitnessOwnerUnique c ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_witnessUnique_quotient_cPlus82Buyer576Signature_impossible
    hit
theorem pickUnique_not_witnessUnique_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (PickUnique c ∧ ¬ WitnessOwnerUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.pickUnique_not_witnessUnique_cPlus82Buyer576Signature_impossible
    hit
theorem not_pickUnique_witnessUnique_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ PickUnique c ∧ WitnessOwnerUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_pickUnique_witnessUnique_cPlus82Buyer576Signature_impossible
    hit
theorem witnessExists_not_discounted_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((∃ h, WitnessOwner h c) ∧ ¬ Discounted c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.witnessExists_not_discounted_cPlus82Buyer576Signature_impossible
    hit
theorem not_witnessExists_discounted_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (∃ h, WitnessOwner h c) ∧ Discounted c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_witnessExists_discounted_cPlus82Buyer576Signature_impossible
    hit
theorem not_ownOne_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ Row314OwnTwoLift.OwnOne c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_ownOne_cPlus82Buyer576Signature_impossible
    hit
theorem not_priceDiscountedIff_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
        Discounted c)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_priceDiscountedIff_cPlus82Buyer576Signature_impossible
    hit
theorem not_terminalMatch_cPlus83Buyer576Signature_impossible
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
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_terminalMatch_cPlus82Buyer576Signature_impossible
    hit
theorem not_cModNine_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 9 = 1) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cModNine_cPlus82Buyer576Signature_impossible
    hit
theorem not_wMod_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_wMod_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 576 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod576_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerWindow_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (CGRowArithmetic.buyer w < c ∧
        c < 2 ^ 30 * CGRowArithmetic.buyer w)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerWindow_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 576 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod64_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 64 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod64_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod64_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 64 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod64_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod32_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 32 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod32_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod32_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 32 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod32_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod16_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 16 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod16_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod16_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 16 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod16_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod8_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 8 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod8_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod8_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 8 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod8_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod4_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 4 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod4_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod4_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 4 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod4_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod2_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 2 = 0) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod2_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod2_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 2 = 0) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod2_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod3_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 3 = 1) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod3_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod3_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 3 = 1) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod3_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod6_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 6 = 4) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod6_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod6_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 6 = 4) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod6_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod12_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 12 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod12_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod12_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 12 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod12_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod24_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 24 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod24_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod24_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 24 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod24_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod48_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 48 = 34) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod48_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod48_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 48 = 34) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod48_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod96_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 96 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod96_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod96_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 96 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod96_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod192_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 192 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod192_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod192_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 192 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod192_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod288_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 288 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod288_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod288_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 288 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod288_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod144_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 144 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod144_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod144_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 144 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod144_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod72_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 72 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod72_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod72_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 72 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod72_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod36_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 36 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod36_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod36_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 36 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod36_cPlus82Buyer576Signature_impossible
    hit
theorem not_cMod18_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 18 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cMod18_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod18_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 18 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod18_cPlus82Buyer576Signature_impossible
    hit
theorem not_buyerMod9_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 9 = 1) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_buyerMod9_cPlus82Buyer576Signature_impossible
    hit
theorem not_diff576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c - CGRowArithmetic.buyer w) % 576 = 0) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_diff576_cPlus82Buyer576Signature_impossible
    hit
theorem not_sum576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + CGRowArithmetic.buyer w) % 576 = 164) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_sum576_cPlus82Buyer576Signature_impossible
    hit
theorem not_prod576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c * CGRowArithmetic.buyer w) % 576 = 388) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_prod576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus2Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 2 * CGRowArithmetic.buyer w) % 576 = 246) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus2Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus3Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 3 * CGRowArithmetic.buyer w) % 576 = 328) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus3Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus4Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 4 * CGRowArithmetic.buyer w) % 576 = 410) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus4Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus5Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 5 * CGRowArithmetic.buyer w) % 576 = 492) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus5Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus6Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 6 * CGRowArithmetic.buyer w) % 576 = 574) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus6Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus7Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 7 * CGRowArithmetic.buyer w) % 576 = 80) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus7Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus8Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 8 * CGRowArithmetic.buyer w) % 576 = 162) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus8Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus9Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 9 * CGRowArithmetic.buyer w) % 576 = 244) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus9Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus10Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 10 * CGRowArithmetic.buyer w) % 576 = 326) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus10Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus11Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 11 * CGRowArithmetic.buyer w) % 576 = 408) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus11Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus12Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 12 * CGRowArithmetic.buyer w) % 576 = 490) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus12Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus13Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 13 * CGRowArithmetic.buyer w) % 576 = 572) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus13Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus14Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 14 * CGRowArithmetic.buyer w) % 576 = 78) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus14Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus15Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 15 * CGRowArithmetic.buyer w) % 576 = 160) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus15Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus16Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 16 * CGRowArithmetic.buyer w) % 576 = 242) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus16Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus17Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 17 * CGRowArithmetic.buyer w) % 576 = 324) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus17Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus18Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 18 * CGRowArithmetic.buyer w) % 576 = 406) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus18Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus19Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 19 * CGRowArithmetic.buyer w) % 576 = 488) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus19Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus20Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 20 * CGRowArithmetic.buyer w) % 576 = 570) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus20Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus21Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 21 * CGRowArithmetic.buyer w) % 576 = 76) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus21Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus22Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 22 * CGRowArithmetic.buyer w) % 576 = 158) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus22Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus23Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 23 * CGRowArithmetic.buyer w) % 576 = 240) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus23Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus24Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 24 * CGRowArithmetic.buyer w) % 576 = 322) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus24Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus25Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 25 * CGRowArithmetic.buyer w) % 576 = 404) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus25Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus26Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 26 * CGRowArithmetic.buyer w) % 576 = 486) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus26Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus27Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 27 * CGRowArithmetic.buyer w) % 576 = 568) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus27Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus28Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 28 * CGRowArithmetic.buyer w) % 576 = 74) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus28Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus29Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 29 * CGRowArithmetic.buyer w) % 576 = 156) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus29Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus30Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 30 * CGRowArithmetic.buyer w) % 576 = 238) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus30Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus31Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 31 * CGRowArithmetic.buyer w) % 576 = 320) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus31Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus32Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 32 * CGRowArithmetic.buyer w) % 576 = 402) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus32Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus33Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 33 * CGRowArithmetic.buyer w) % 576 = 484) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus33Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus34Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 34 * CGRowArithmetic.buyer w) % 576 = 566) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus34Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus35Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 35 * CGRowArithmetic.buyer w) % 576 = 72) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus35Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus36Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 36 * CGRowArithmetic.buyer w) % 576 = 154) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus36Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus37Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 37 * CGRowArithmetic.buyer w) % 576 = 236) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus37Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus38Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 38 * CGRowArithmetic.buyer w) % 576 = 318) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus38Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus39Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 39 * CGRowArithmetic.buyer w) % 576 = 400) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus39Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus40Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 40 * CGRowArithmetic.buyer w) % 576 = 482) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus40Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus41Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 41 * CGRowArithmetic.buyer w) % 576 = 564) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus41Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus42Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 42 * CGRowArithmetic.buyer w) % 576 = 70) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus42Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus43Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 43 * CGRowArithmetic.buyer w) % 576 = 152) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus43Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus44Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 44 * CGRowArithmetic.buyer w) % 576 = 234) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus44Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus45Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 45 * CGRowArithmetic.buyer w) % 576 = 316) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus45Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus46Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 46 * CGRowArithmetic.buyer w) % 576 = 398) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus46Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus47Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 47 * CGRowArithmetic.buyer w) % 576 = 480) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus47Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus48Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 48 * CGRowArithmetic.buyer w) % 576 = 562) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus48Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus49Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 49 * CGRowArithmetic.buyer w) % 576 = 68) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus49Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus50Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 50 * CGRowArithmetic.buyer w) % 576 = 150) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus50Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus51Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 51 * CGRowArithmetic.buyer w) % 576 = 232) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus51Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus52Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 52 * CGRowArithmetic.buyer w) % 576 = 314) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus52Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus53Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 53 * CGRowArithmetic.buyer w) % 576 = 396) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus53Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus54Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 54 * CGRowArithmetic.buyer w) % 576 = 478) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus54Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus55Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 55 * CGRowArithmetic.buyer w) % 576 = 560) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus55Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus56Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 56 * CGRowArithmetic.buyer w) % 576 = 66) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus56Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus57Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 57 * CGRowArithmetic.buyer w) % 576 = 148) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus57Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus58Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 58 * CGRowArithmetic.buyer w) % 576 = 230) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus58Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus59Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 59 * CGRowArithmetic.buyer w) % 576 = 312) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus59Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus60Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 60 * CGRowArithmetic.buyer w) % 576 = 394) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus60Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus61Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 61 * CGRowArithmetic.buyer w) % 576 = 476) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus61Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus62Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 62 * CGRowArithmetic.buyer w) % 576 = 558) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus62Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus63Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 63 * CGRowArithmetic.buyer w) % 576 = 64) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus63Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus64Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 64 * CGRowArithmetic.buyer w) % 576 = 146) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus64Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus65Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 65 * CGRowArithmetic.buyer w) % 576 = 228) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus65Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus66Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 66 * CGRowArithmetic.buyer w) % 576 = 310) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus66Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus67Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 67 * CGRowArithmetic.buyer w) % 576 = 392) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus67Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus68Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 68 * CGRowArithmetic.buyer w) % 576 = 474) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus68Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus69Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 69 * CGRowArithmetic.buyer w) % 576 = 556) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus69Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus70Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 70 * CGRowArithmetic.buyer w) % 576 = 62) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus70Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus71Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 71 * CGRowArithmetic.buyer w) % 576 = 144) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus71Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus72Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 72 * CGRowArithmetic.buyer w) % 576 = 226) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus72Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus73Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 73 * CGRowArithmetic.buyer w) % 576 = 308) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus73Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus74Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 74 * CGRowArithmetic.buyer w) % 576 = 390) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus74Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus75Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 75 * CGRowArithmetic.buyer w) % 576 = 472) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus75Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus76Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 76 * CGRowArithmetic.buyer w) % 576 = 554) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus76Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus77Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 77 * CGRowArithmetic.buyer w) % 576 = 60) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus77Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus78Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 78 * CGRowArithmetic.buyer w) % 576 = 142) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus78Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus79Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 79 * CGRowArithmetic.buyer w) % 576 = 224) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus79Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus80Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 80 * CGRowArithmetic.buyer w) % 576 = 306) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus80Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus81Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 81 * CGRowArithmetic.buyer w) % 576 = 388) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus81Buyer576_cPlus82Buyer576Signature_impossible
    hit
theorem not_cPlus82Buyer576_cPlus83Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 82 * CGRowArithmetic.buyer w) % 576 = 470) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus82B576SigRecovery.not_cPlus82Buyer576_impossible
    hit

/-- Failure of (c + 83 * buyer w) % 576 = 552 is impossible. -/
theorem not_cPlus83Buyer576_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 83 * CGRowArithmetic.buyer w) % 576 = 552) := by
  intro hnot
  exact hnot
    (sevenRow_c_add_eighty_three_buyer_mod_576 hit)

/-- Six signatures cover every helper. -/
theorem ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_signature_cover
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
        c % 96 = 82 ∧
        CGRowArithmetic.buyer w % 96 = 82 ∧
        c % 192 = 82 ∧
        CGRowArithmetic.buyer w % 192 = 82 ∧
        c % 288 = 82 ∧
        CGRowArithmetic.buyer w % 288 = 82 ∧
        c % 144 = 82 ∧
        CGRowArithmetic.buyer w % 144 = 82 ∧
        c % 72 = 10 ∧
        CGRowArithmetic.buyer w % 72 = 10 ∧
        c % 36 = 10 ∧
        CGRowArithmetic.buyer w % 36 = 10 ∧
        c % 18 = 10 ∧
        CGRowArithmetic.buyer w % 18 = 10 ∧
        CGRowArithmetic.buyer w % 9 = 1 ∧
        (c - CGRowArithmetic.buyer w) % 576 = 0 ∧
        (c + CGRowArithmetic.buyer w) % 576 = 164 ∧
        (c * CGRowArithmetic.buyer w) % 576 = 388 ∧
        (c + 2 * CGRowArithmetic.buyer w) % 576 = 246 ∧
        (c + 3 * CGRowArithmetic.buyer w) % 576 = 328 ∧
        (c + 4 * CGRowArithmetic.buyer w) % 576 = 410 ∧
        (c + 5 * CGRowArithmetic.buyer w) % 576 = 492 ∧
        (c + 6 * CGRowArithmetic.buyer w) % 576 = 574 ∧
        (c + 7 * CGRowArithmetic.buyer w) % 576 = 80 ∧
        (c + 8 * CGRowArithmetic.buyer w) % 576 = 162 ∧
        (c + 9 * CGRowArithmetic.buyer w) % 576 = 244 ∧
        (c + 10 * CGRowArithmetic.buyer w) % 576 = 326 ∧
        (c + 11 * CGRowArithmetic.buyer w) % 576 = 408 ∧
        (c + 12 * CGRowArithmetic.buyer w) % 576 = 490 ∧
        (c + 13 * CGRowArithmetic.buyer w) % 576 = 572 ∧
        (c + 14 * CGRowArithmetic.buyer w) % 576 = 78 ∧
        (c + 15 * CGRowArithmetic.buyer w) % 576 = 160 ∧
        (c + 16 * CGRowArithmetic.buyer w) % 576 = 242 ∧
        (c + 17 * CGRowArithmetic.buyer w) % 576 = 324 ∧
        (c + 18 * CGRowArithmetic.buyer w) % 576 = 406 ∧
        (c + 19 * CGRowArithmetic.buyer w) % 576 = 488 ∧
        (c + 20 * CGRowArithmetic.buyer w) % 576 = 570 ∧
        (c + 21 * CGRowArithmetic.buyer w) % 576 = 76 ∧
        (c + 22 * CGRowArithmetic.buyer w) % 576 = 158 ∧
        (c + 23 * CGRowArithmetic.buyer w) % 576 = 240 ∧
        (c + 24 * CGRowArithmetic.buyer w) % 576 = 322 ∧
        (c + 25 * CGRowArithmetic.buyer w) % 576 = 404 ∧
        (c + 26 * CGRowArithmetic.buyer w) % 576 = 486 ∧
        (c + 27 * CGRowArithmetic.buyer w) % 576 = 568 ∧
        (c + 28 * CGRowArithmetic.buyer w) % 576 = 74 ∧
        (c + 29 * CGRowArithmetic.buyer w) % 576 = 156 ∧
        (c + 30 * CGRowArithmetic.buyer w) % 576 = 238 ∧
        (c + 31 * CGRowArithmetic.buyer w) % 576 = 320 ∧
        (c + 32 * CGRowArithmetic.buyer w) % 576 = 402 ∧
        (c + 33 * CGRowArithmetic.buyer w) % 576 = 484 ∧
        (c + 34 * CGRowArithmetic.buyer w) % 576 = 566 ∧
        (c + 35 * CGRowArithmetic.buyer w) % 576 = 72 ∧
        (c + 36 * CGRowArithmetic.buyer w) % 576 = 154 ∧
        (c + 37 * CGRowArithmetic.buyer w) % 576 = 236 ∧
        (c + 38 * CGRowArithmetic.buyer w) % 576 = 318 ∧
        (c + 39 * CGRowArithmetic.buyer w) % 576 = 400 ∧
        (c + 40 * CGRowArithmetic.buyer w) % 576 = 482 ∧
        (c + 41 * CGRowArithmetic.buyer w) % 576 = 564 ∧
        (c + 42 * CGRowArithmetic.buyer w) % 576 = 70 ∧
        (c + 43 * CGRowArithmetic.buyer w) % 576 = 152 ∧
        (c + 44 * CGRowArithmetic.buyer w) % 576 = 234 ∧
        (c + 45 * CGRowArithmetic.buyer w) % 576 = 316 ∧
        (c + 46 * CGRowArithmetic.buyer w) % 576 = 398 ∧
        (c + 47 * CGRowArithmetic.buyer w) % 576 = 480 ∧
        (c + 48 * CGRowArithmetic.buyer w) % 576 = 562 ∧
        (c + 49 * CGRowArithmetic.buyer w) % 576 = 68 ∧
        (c + 50 * CGRowArithmetic.buyer w) % 576 = 150 ∧
        (c + 51 * CGRowArithmetic.buyer w) % 576 = 232 ∧
        (c + 52 * CGRowArithmetic.buyer w) % 576 = 314 ∧
        (c + 53 * CGRowArithmetic.buyer w) % 576 = 396 ∧
        (c + 54 * CGRowArithmetic.buyer w) % 576 = 478 ∧
        (c + 55 * CGRowArithmetic.buyer w) % 576 = 560 ∧
        (c + 56 * CGRowArithmetic.buyer w) % 576 = 66 ∧
        (c + 57 * CGRowArithmetic.buyer w) % 576 = 148 ∧
        (c + 58 * CGRowArithmetic.buyer w) % 576 = 230 ∧
        (c + 59 * CGRowArithmetic.buyer w) % 576 = 312 ∧
        (c + 60 * CGRowArithmetic.buyer w) % 576 = 394 ∧
        (c + 61 * CGRowArithmetic.buyer w) % 576 = 476 ∧
        (c + 62 * CGRowArithmetic.buyer w) % 576 = 558 ∧
        (c + 63 * CGRowArithmetic.buyer w) % 576 = 64 ∧
        (c + 64 * CGRowArithmetic.buyer w) % 576 = 146 ∧
        (c + 65 * CGRowArithmetic.buyer w) % 576 = 228 ∧
        (c + 66 * CGRowArithmetic.buyer w) % 576 = 310 ∧
        (c + 67 * CGRowArithmetic.buyer w) % 576 = 392 ∧
        (c + 68 * CGRowArithmetic.buyer w) % 576 = 474 ∧
        (c + 69 * CGRowArithmetic.buyer w) % 576 = 556 ∧
        (c + 70 * CGRowArithmetic.buyer w) % 576 = 62 ∧
        (c + 71 * CGRowArithmetic.buyer w) % 576 = 144 ∧
        (c + 72 * CGRowArithmetic.buyer w) % 576 = 226 ∧
        (c + 73 * CGRowArithmetic.buyer w) % 576 = 308 ∧
        (c + 74 * CGRowArithmetic.buyer w) % 576 = 390 ∧
        (c + 75 * CGRowArithmetic.buyer w) % 576 = 472 ∧
        (c + 76 * CGRowArithmetic.buyer w) % 576 = 554 ∧
        (c + 77 * CGRowArithmetic.buyer w) % 576 = 60 ∧
        (c + 78 * CGRowArithmetic.buyer w) % 576 = 142 ∧
        (c + 79 * CGRowArithmetic.buyer w) % 576 = 224 ∧
        (c + 80 * CGRowArithmetic.buyer w) % 576 = 306 ∧
        (c + 81 * CGRowArithmetic.buyer w) % 576 = 388 ∧
        (c + 82 * CGRowArithmetic.buyer w) % 576 = 470 ∧
        (c + 83 * CGRowArithmetic.buyer w) % 576 = 552) ∨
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
        c % 96 = 82 ∧
        CGRowArithmetic.buyer w % 96 = 82 ∧
        c % 192 = 82 ∧
        CGRowArithmetic.buyer w % 192 = 82 ∧
        c % 288 = 82 ∧
        CGRowArithmetic.buyer w % 288 = 82 ∧
        c % 144 = 82 ∧
        CGRowArithmetic.buyer w % 144 = 82 ∧
        c % 72 = 10 ∧
        CGRowArithmetic.buyer w % 72 = 10 ∧
        c % 36 = 10 ∧
        CGRowArithmetic.buyer w % 36 = 10 ∧
        c % 18 = 10 ∧
        CGRowArithmetic.buyer w % 18 = 10 ∧
        CGRowArithmetic.buyer w % 9 = 1 ∧
        (c - CGRowArithmetic.buyer w) % 576 = 0 ∧
        (c + CGRowArithmetic.buyer w) % 576 = 164 ∧
        (c * CGRowArithmetic.buyer w) % 576 = 388 ∧
        (c + 2 * CGRowArithmetic.buyer w) % 576 = 246 ∧
        (c + 3 * CGRowArithmetic.buyer w) % 576 = 328 ∧
        (c + 4 * CGRowArithmetic.buyer w) % 576 = 410 ∧
        (c + 5 * CGRowArithmetic.buyer w) % 576 = 492 ∧
        (c + 6 * CGRowArithmetic.buyer w) % 576 = 574 ∧
        (c + 7 * CGRowArithmetic.buyer w) % 576 = 80 ∧
        (c + 8 * CGRowArithmetic.buyer w) % 576 = 162 ∧
        (c + 9 * CGRowArithmetic.buyer w) % 576 = 244 ∧
        (c + 10 * CGRowArithmetic.buyer w) % 576 = 326 ∧
        (c + 11 * CGRowArithmetic.buyer w) % 576 = 408 ∧
        (c + 12 * CGRowArithmetic.buyer w) % 576 = 490 ∧
        (c + 13 * CGRowArithmetic.buyer w) % 576 = 572 ∧
        (c + 14 * CGRowArithmetic.buyer w) % 576 = 78 ∧
        (c + 15 * CGRowArithmetic.buyer w) % 576 = 160 ∧
        (c + 16 * CGRowArithmetic.buyer w) % 576 = 242 ∧
        (c + 17 * CGRowArithmetic.buyer w) % 576 = 324 ∧
        (c + 18 * CGRowArithmetic.buyer w) % 576 = 406 ∧
        (c + 19 * CGRowArithmetic.buyer w) % 576 = 488 ∧
        (c + 20 * CGRowArithmetic.buyer w) % 576 = 570 ∧
        (c + 21 * CGRowArithmetic.buyer w) % 576 = 76 ∧
        (c + 22 * CGRowArithmetic.buyer w) % 576 = 158 ∧
        (c + 23 * CGRowArithmetic.buyer w) % 576 = 240 ∧
        (c + 24 * CGRowArithmetic.buyer w) % 576 = 322 ∧
        (c + 25 * CGRowArithmetic.buyer w) % 576 = 404 ∧
        (c + 26 * CGRowArithmetic.buyer w) % 576 = 486 ∧
        (c + 27 * CGRowArithmetic.buyer w) % 576 = 568 ∧
        (c + 28 * CGRowArithmetic.buyer w) % 576 = 74 ∧
        (c + 29 * CGRowArithmetic.buyer w) % 576 = 156 ∧
        (c + 30 * CGRowArithmetic.buyer w) % 576 = 238 ∧
        (c + 31 * CGRowArithmetic.buyer w) % 576 = 320 ∧
        (c + 32 * CGRowArithmetic.buyer w) % 576 = 402 ∧
        (c + 33 * CGRowArithmetic.buyer w) % 576 = 484 ∧
        (c + 34 * CGRowArithmetic.buyer w) % 576 = 566 ∧
        (c + 35 * CGRowArithmetic.buyer w) % 576 = 72 ∧
        (c + 36 * CGRowArithmetic.buyer w) % 576 = 154 ∧
        (c + 37 * CGRowArithmetic.buyer w) % 576 = 236 ∧
        (c + 38 * CGRowArithmetic.buyer w) % 576 = 318 ∧
        (c + 39 * CGRowArithmetic.buyer w) % 576 = 400 ∧
        (c + 40 * CGRowArithmetic.buyer w) % 576 = 482 ∧
        (c + 41 * CGRowArithmetic.buyer w) % 576 = 564 ∧
        (c + 42 * CGRowArithmetic.buyer w) % 576 = 70 ∧
        (c + 43 * CGRowArithmetic.buyer w) % 576 = 152 ∧
        (c + 44 * CGRowArithmetic.buyer w) % 576 = 234 ∧
        (c + 45 * CGRowArithmetic.buyer w) % 576 = 316 ∧
        (c + 46 * CGRowArithmetic.buyer w) % 576 = 398 ∧
        (c + 47 * CGRowArithmetic.buyer w) % 576 = 480 ∧
        (c + 48 * CGRowArithmetic.buyer w) % 576 = 562 ∧
        (c + 49 * CGRowArithmetic.buyer w) % 576 = 68 ∧
        (c + 50 * CGRowArithmetic.buyer w) % 576 = 150 ∧
        (c + 51 * CGRowArithmetic.buyer w) % 576 = 232 ∧
        (c + 52 * CGRowArithmetic.buyer w) % 576 = 314 ∧
        (c + 53 * CGRowArithmetic.buyer w) % 576 = 396 ∧
        (c + 54 * CGRowArithmetic.buyer w) % 576 = 478 ∧
        (c + 55 * CGRowArithmetic.buyer w) % 576 = 560 ∧
        (c + 56 * CGRowArithmetic.buyer w) % 576 = 66 ∧
        (c + 57 * CGRowArithmetic.buyer w) % 576 = 148 ∧
        (c + 58 * CGRowArithmetic.buyer w) % 576 = 230 ∧
        (c + 59 * CGRowArithmetic.buyer w) % 576 = 312 ∧
        (c + 60 * CGRowArithmetic.buyer w) % 576 = 394 ∧
        (c + 61 * CGRowArithmetic.buyer w) % 576 = 476 ∧
        (c + 62 * CGRowArithmetic.buyer w) % 576 = 558 ∧
        (c + 63 * CGRowArithmetic.buyer w) % 576 = 64 ∧
        (c + 64 * CGRowArithmetic.buyer w) % 576 = 146 ∧
        (c + 65 * CGRowArithmetic.buyer w) % 576 = 228 ∧
        (c + 66 * CGRowArithmetic.buyer w) % 576 = 310 ∧
        (c + 67 * CGRowArithmetic.buyer w) % 576 = 392 ∧
        (c + 68 * CGRowArithmetic.buyer w) % 576 = 474 ∧
        (c + 69 * CGRowArithmetic.buyer w) % 576 = 556 ∧
        (c + 70 * CGRowArithmetic.buyer w) % 576 = 62 ∧
        (c + 71 * CGRowArithmetic.buyer w) % 576 = 144 ∧
        (c + 72 * CGRowArithmetic.buyer w) % 576 = 226 ∧
        (c + 73 * CGRowArithmetic.buyer w) % 576 = 308 ∧
        (c + 74 * CGRowArithmetic.buyer w) % 576 = 390 ∧
        (c + 75 * CGRowArithmetic.buyer w) % 576 = 472 ∧
        (c + 76 * CGRowArithmetic.buyer w) % 576 = 554 ∧
        (c + 77 * CGRowArithmetic.buyer w) % 576 = 60 ∧
        (c + 78 * CGRowArithmetic.buyer w) % 576 = 142 ∧
        (c + 79 * CGRowArithmetic.buyer w) % 576 = 224 ∧
        (c + 80 * CGRowArithmetic.buyer w) % 576 = 306 ∧
        (c + 81 * CGRowArithmetic.buyer w) % 576 = 388 ∧
        (c + 82 * CGRowArithmetic.buyer w) % 576 = 470 ∧
        (c + 83 * CGRowArithmetic.buyer w) % 576 = 552) ∨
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
        c % 96 = 82 ∧
        CGRowArithmetic.buyer w % 96 = 82 ∧
        c % 192 = 82 ∧
        CGRowArithmetic.buyer w % 192 = 82 ∧
        c % 288 = 82 ∧
        CGRowArithmetic.buyer w % 288 = 82 ∧
        c % 144 = 82 ∧
        CGRowArithmetic.buyer w % 144 = 82 ∧
        c % 72 = 10 ∧
        CGRowArithmetic.buyer w % 72 = 10 ∧
        c % 36 = 10 ∧
        CGRowArithmetic.buyer w % 36 = 10 ∧
        c % 18 = 10 ∧
        CGRowArithmetic.buyer w % 18 = 10 ∧
        CGRowArithmetic.buyer w % 9 = 1 ∧
        (c - CGRowArithmetic.buyer w) % 576 = 0 ∧
        (c + CGRowArithmetic.buyer w) % 576 = 164 ∧
        (c * CGRowArithmetic.buyer w) % 576 = 388 ∧
        (c + 2 * CGRowArithmetic.buyer w) % 576 = 246 ∧
        (c + 3 * CGRowArithmetic.buyer w) % 576 = 328 ∧
        (c + 4 * CGRowArithmetic.buyer w) % 576 = 410 ∧
        (c + 5 * CGRowArithmetic.buyer w) % 576 = 492 ∧
        (c + 6 * CGRowArithmetic.buyer w) % 576 = 574 ∧
        (c + 7 * CGRowArithmetic.buyer w) % 576 = 80 ∧
        (c + 8 * CGRowArithmetic.buyer w) % 576 = 162 ∧
        (c + 9 * CGRowArithmetic.buyer w) % 576 = 244 ∧
        (c + 10 * CGRowArithmetic.buyer w) % 576 = 326 ∧
        (c + 11 * CGRowArithmetic.buyer w) % 576 = 408 ∧
        (c + 12 * CGRowArithmetic.buyer w) % 576 = 490 ∧
        (c + 13 * CGRowArithmetic.buyer w) % 576 = 572 ∧
        (c + 14 * CGRowArithmetic.buyer w) % 576 = 78 ∧
        (c + 15 * CGRowArithmetic.buyer w) % 576 = 160 ∧
        (c + 16 * CGRowArithmetic.buyer w) % 576 = 242 ∧
        (c + 17 * CGRowArithmetic.buyer w) % 576 = 324 ∧
        (c + 18 * CGRowArithmetic.buyer w) % 576 = 406 ∧
        (c + 19 * CGRowArithmetic.buyer w) % 576 = 488 ∧
        (c + 20 * CGRowArithmetic.buyer w) % 576 = 570 ∧
        (c + 21 * CGRowArithmetic.buyer w) % 576 = 76 ∧
        (c + 22 * CGRowArithmetic.buyer w) % 576 = 158 ∧
        (c + 23 * CGRowArithmetic.buyer w) % 576 = 240 ∧
        (c + 24 * CGRowArithmetic.buyer w) % 576 = 322 ∧
        (c + 25 * CGRowArithmetic.buyer w) % 576 = 404 ∧
        (c + 26 * CGRowArithmetic.buyer w) % 576 = 486 ∧
        (c + 27 * CGRowArithmetic.buyer w) % 576 = 568 ∧
        (c + 28 * CGRowArithmetic.buyer w) % 576 = 74 ∧
        (c + 29 * CGRowArithmetic.buyer w) % 576 = 156 ∧
        (c + 30 * CGRowArithmetic.buyer w) % 576 = 238 ∧
        (c + 31 * CGRowArithmetic.buyer w) % 576 = 320 ∧
        (c + 32 * CGRowArithmetic.buyer w) % 576 = 402 ∧
        (c + 33 * CGRowArithmetic.buyer w) % 576 = 484 ∧
        (c + 34 * CGRowArithmetic.buyer w) % 576 = 566 ∧
        (c + 35 * CGRowArithmetic.buyer w) % 576 = 72 ∧
        (c + 36 * CGRowArithmetic.buyer w) % 576 = 154 ∧
        (c + 37 * CGRowArithmetic.buyer w) % 576 = 236 ∧
        (c + 38 * CGRowArithmetic.buyer w) % 576 = 318 ∧
        (c + 39 * CGRowArithmetic.buyer w) % 576 = 400 ∧
        (c + 40 * CGRowArithmetic.buyer w) % 576 = 482 ∧
        (c + 41 * CGRowArithmetic.buyer w) % 576 = 564 ∧
        (c + 42 * CGRowArithmetic.buyer w) % 576 = 70 ∧
        (c + 43 * CGRowArithmetic.buyer w) % 576 = 152 ∧
        (c + 44 * CGRowArithmetic.buyer w) % 576 = 234 ∧
        (c + 45 * CGRowArithmetic.buyer w) % 576 = 316 ∧
        (c + 46 * CGRowArithmetic.buyer w) % 576 = 398 ∧
        (c + 47 * CGRowArithmetic.buyer w) % 576 = 480 ∧
        (c + 48 * CGRowArithmetic.buyer w) % 576 = 562 ∧
        (c + 49 * CGRowArithmetic.buyer w) % 576 = 68 ∧
        (c + 50 * CGRowArithmetic.buyer w) % 576 = 150 ∧
        (c + 51 * CGRowArithmetic.buyer w) % 576 = 232 ∧
        (c + 52 * CGRowArithmetic.buyer w) % 576 = 314 ∧
        (c + 53 * CGRowArithmetic.buyer w) % 576 = 396 ∧
        (c + 54 * CGRowArithmetic.buyer w) % 576 = 478 ∧
        (c + 55 * CGRowArithmetic.buyer w) % 576 = 560 ∧
        (c + 56 * CGRowArithmetic.buyer w) % 576 = 66 ∧
        (c + 57 * CGRowArithmetic.buyer w) % 576 = 148 ∧
        (c + 58 * CGRowArithmetic.buyer w) % 576 = 230 ∧
        (c + 59 * CGRowArithmetic.buyer w) % 576 = 312 ∧
        (c + 60 * CGRowArithmetic.buyer w) % 576 = 394 ∧
        (c + 61 * CGRowArithmetic.buyer w) % 576 = 476 ∧
        (c + 62 * CGRowArithmetic.buyer w) % 576 = 558 ∧
        (c + 63 * CGRowArithmetic.buyer w) % 576 = 64 ∧
        (c + 64 * CGRowArithmetic.buyer w) % 576 = 146 ∧
        (c + 65 * CGRowArithmetic.buyer w) % 576 = 228 ∧
        (c + 66 * CGRowArithmetic.buyer w) % 576 = 310 ∧
        (c + 67 * CGRowArithmetic.buyer w) % 576 = 392 ∧
        (c + 68 * CGRowArithmetic.buyer w) % 576 = 474 ∧
        (c + 69 * CGRowArithmetic.buyer w) % 576 = 556 ∧
        (c + 70 * CGRowArithmetic.buyer w) % 576 = 62 ∧
        (c + 71 * CGRowArithmetic.buyer w) % 576 = 144 ∧
        (c + 72 * CGRowArithmetic.buyer w) % 576 = 226 ∧
        (c + 73 * CGRowArithmetic.buyer w) % 576 = 308 ∧
        (c + 74 * CGRowArithmetic.buyer w) % 576 = 390 ∧
        (c + 75 * CGRowArithmetic.buyer w) % 576 = 472 ∧
        (c + 76 * CGRowArithmetic.buyer w) % 576 = 554 ∧
        (c + 77 * CGRowArithmetic.buyer w) % 576 = 60 ∧
        (c + 78 * CGRowArithmetic.buyer w) % 576 = 142 ∧
        (c + 79 * CGRowArithmetic.buyer w) % 576 = 224 ∧
        (c + 80 * CGRowArithmetic.buyer w) % 576 = 306 ∧
        (c + 81 * CGRowArithmetic.buyer w) % 576 = 388 ∧
        (c + 82 * CGRowArithmetic.buyer w) % 576 = 470 ∧
        (c + 83 * CGRowArithmetic.buyer w) % 576 = 552) ∨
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
        c % 96 = 82 ∧
        CGRowArithmetic.buyer w % 96 = 82 ∧
        c % 192 = 82 ∧
        CGRowArithmetic.buyer w % 192 = 82 ∧
        c % 288 = 82 ∧
        CGRowArithmetic.buyer w % 288 = 82 ∧
        c % 144 = 82 ∧
        CGRowArithmetic.buyer w % 144 = 82 ∧
        c % 72 = 10 ∧
        CGRowArithmetic.buyer w % 72 = 10 ∧
        c % 36 = 10 ∧
        CGRowArithmetic.buyer w % 36 = 10 ∧
        c % 18 = 10 ∧
        CGRowArithmetic.buyer w % 18 = 10 ∧
        CGRowArithmetic.buyer w % 9 = 1 ∧
        (c - CGRowArithmetic.buyer w) % 576 = 0 ∧
        (c + CGRowArithmetic.buyer w) % 576 = 164 ∧
        (c * CGRowArithmetic.buyer w) % 576 = 388 ∧
        (c + 2 * CGRowArithmetic.buyer w) % 576 = 246 ∧
        (c + 3 * CGRowArithmetic.buyer w) % 576 = 328 ∧
        (c + 4 * CGRowArithmetic.buyer w) % 576 = 410 ∧
        (c + 5 * CGRowArithmetic.buyer w) % 576 = 492 ∧
        (c + 6 * CGRowArithmetic.buyer w) % 576 = 574 ∧
        (c + 7 * CGRowArithmetic.buyer w) % 576 = 80 ∧
        (c + 8 * CGRowArithmetic.buyer w) % 576 = 162 ∧
        (c + 9 * CGRowArithmetic.buyer w) % 576 = 244 ∧
        (c + 10 * CGRowArithmetic.buyer w) % 576 = 326 ∧
        (c + 11 * CGRowArithmetic.buyer w) % 576 = 408 ∧
        (c + 12 * CGRowArithmetic.buyer w) % 576 = 490 ∧
        (c + 13 * CGRowArithmetic.buyer w) % 576 = 572 ∧
        (c + 14 * CGRowArithmetic.buyer w) % 576 = 78 ∧
        (c + 15 * CGRowArithmetic.buyer w) % 576 = 160 ∧
        (c + 16 * CGRowArithmetic.buyer w) % 576 = 242 ∧
        (c + 17 * CGRowArithmetic.buyer w) % 576 = 324 ∧
        (c + 18 * CGRowArithmetic.buyer w) % 576 = 406 ∧
        (c + 19 * CGRowArithmetic.buyer w) % 576 = 488 ∧
        (c + 20 * CGRowArithmetic.buyer w) % 576 = 570 ∧
        (c + 21 * CGRowArithmetic.buyer w) % 576 = 76 ∧
        (c + 22 * CGRowArithmetic.buyer w) % 576 = 158 ∧
        (c + 23 * CGRowArithmetic.buyer w) % 576 = 240 ∧
        (c + 24 * CGRowArithmetic.buyer w) % 576 = 322 ∧
        (c + 25 * CGRowArithmetic.buyer w) % 576 = 404 ∧
        (c + 26 * CGRowArithmetic.buyer w) % 576 = 486 ∧
        (c + 27 * CGRowArithmetic.buyer w) % 576 = 568 ∧
        (c + 28 * CGRowArithmetic.buyer w) % 576 = 74 ∧
        (c + 29 * CGRowArithmetic.buyer w) % 576 = 156 ∧
        (c + 30 * CGRowArithmetic.buyer w) % 576 = 238 ∧
        (c + 31 * CGRowArithmetic.buyer w) % 576 = 320 ∧
        (c + 32 * CGRowArithmetic.buyer w) % 576 = 402 ∧
        (c + 33 * CGRowArithmetic.buyer w) % 576 = 484 ∧
        (c + 34 * CGRowArithmetic.buyer w) % 576 = 566 ∧
        (c + 35 * CGRowArithmetic.buyer w) % 576 = 72 ∧
        (c + 36 * CGRowArithmetic.buyer w) % 576 = 154 ∧
        (c + 37 * CGRowArithmetic.buyer w) % 576 = 236 ∧
        (c + 38 * CGRowArithmetic.buyer w) % 576 = 318 ∧
        (c + 39 * CGRowArithmetic.buyer w) % 576 = 400 ∧
        (c + 40 * CGRowArithmetic.buyer w) % 576 = 482 ∧
        (c + 41 * CGRowArithmetic.buyer w) % 576 = 564 ∧
        (c + 42 * CGRowArithmetic.buyer w) % 576 = 70 ∧
        (c + 43 * CGRowArithmetic.buyer w) % 576 = 152 ∧
        (c + 44 * CGRowArithmetic.buyer w) % 576 = 234 ∧
        (c + 45 * CGRowArithmetic.buyer w) % 576 = 316 ∧
        (c + 46 * CGRowArithmetic.buyer w) % 576 = 398 ∧
        (c + 47 * CGRowArithmetic.buyer w) % 576 = 480 ∧
        (c + 48 * CGRowArithmetic.buyer w) % 576 = 562 ∧
        (c + 49 * CGRowArithmetic.buyer w) % 576 = 68 ∧
        (c + 50 * CGRowArithmetic.buyer w) % 576 = 150 ∧
        (c + 51 * CGRowArithmetic.buyer w) % 576 = 232 ∧
        (c + 52 * CGRowArithmetic.buyer w) % 576 = 314 ∧
        (c + 53 * CGRowArithmetic.buyer w) % 576 = 396 ∧
        (c + 54 * CGRowArithmetic.buyer w) % 576 = 478 ∧
        (c + 55 * CGRowArithmetic.buyer w) % 576 = 560 ∧
        (c + 56 * CGRowArithmetic.buyer w) % 576 = 66 ∧
        (c + 57 * CGRowArithmetic.buyer w) % 576 = 148 ∧
        (c + 58 * CGRowArithmetic.buyer w) % 576 = 230 ∧
        (c + 59 * CGRowArithmetic.buyer w) % 576 = 312 ∧
        (c + 60 * CGRowArithmetic.buyer w) % 576 = 394 ∧
        (c + 61 * CGRowArithmetic.buyer w) % 576 = 476 ∧
        (c + 62 * CGRowArithmetic.buyer w) % 576 = 558 ∧
        (c + 63 * CGRowArithmetic.buyer w) % 576 = 64 ∧
        (c + 64 * CGRowArithmetic.buyer w) % 576 = 146 ∧
        (c + 65 * CGRowArithmetic.buyer w) % 576 = 228 ∧
        (c + 66 * CGRowArithmetic.buyer w) % 576 = 310 ∧
        (c + 67 * CGRowArithmetic.buyer w) % 576 = 392 ∧
        (c + 68 * CGRowArithmetic.buyer w) % 576 = 474 ∧
        (c + 69 * CGRowArithmetic.buyer w) % 576 = 556 ∧
        (c + 70 * CGRowArithmetic.buyer w) % 576 = 62 ∧
        (c + 71 * CGRowArithmetic.buyer w) % 576 = 144 ∧
        (c + 72 * CGRowArithmetic.buyer w) % 576 = 226 ∧
        (c + 73 * CGRowArithmetic.buyer w) % 576 = 308 ∧
        (c + 74 * CGRowArithmetic.buyer w) % 576 = 390 ∧
        (c + 75 * CGRowArithmetic.buyer w) % 576 = 472 ∧
        (c + 76 * CGRowArithmetic.buyer w) % 576 = 554 ∧
        (c + 77 * CGRowArithmetic.buyer w) % 576 = 60 ∧
        (c + 78 * CGRowArithmetic.buyer w) % 576 = 142 ∧
        (c + 79 * CGRowArithmetic.buyer w) % 576 = 224 ∧
        (c + 80 * CGRowArithmetic.buyer w) % 576 = 306 ∧
        (c + 81 * CGRowArithmetic.buyer w) % 576 = 388 ∧
        (c + 82 * CGRowArithmetic.buyer w) % 576 = 470 ∧
        (c + 83 * CGRowArithmetic.buyer w) % 576 = 552) ∨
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
        c % 96 = 82 ∧
        CGRowArithmetic.buyer w % 96 = 82 ∧
        c % 192 = 82 ∧
        CGRowArithmetic.buyer w % 192 = 82 ∧
        c % 288 = 82 ∧
        CGRowArithmetic.buyer w % 288 = 82 ∧
        c % 144 = 82 ∧
        CGRowArithmetic.buyer w % 144 = 82 ∧
        c % 72 = 10 ∧
        CGRowArithmetic.buyer w % 72 = 10 ∧
        c % 36 = 10 ∧
        CGRowArithmetic.buyer w % 36 = 10 ∧
        c % 18 = 10 ∧
        CGRowArithmetic.buyer w % 18 = 10 ∧
        CGRowArithmetic.buyer w % 9 = 1 ∧
        (c - CGRowArithmetic.buyer w) % 576 = 0 ∧
        (c + CGRowArithmetic.buyer w) % 576 = 164 ∧
        (c * CGRowArithmetic.buyer w) % 576 = 388 ∧
        (c + 2 * CGRowArithmetic.buyer w) % 576 = 246 ∧
        (c + 3 * CGRowArithmetic.buyer w) % 576 = 328 ∧
        (c + 4 * CGRowArithmetic.buyer w) % 576 = 410 ∧
        (c + 5 * CGRowArithmetic.buyer w) % 576 = 492 ∧
        (c + 6 * CGRowArithmetic.buyer w) % 576 = 574 ∧
        (c + 7 * CGRowArithmetic.buyer w) % 576 = 80 ∧
        (c + 8 * CGRowArithmetic.buyer w) % 576 = 162 ∧
        (c + 9 * CGRowArithmetic.buyer w) % 576 = 244 ∧
        (c + 10 * CGRowArithmetic.buyer w) % 576 = 326 ∧
        (c + 11 * CGRowArithmetic.buyer w) % 576 = 408 ∧
        (c + 12 * CGRowArithmetic.buyer w) % 576 = 490 ∧
        (c + 13 * CGRowArithmetic.buyer w) % 576 = 572 ∧
        (c + 14 * CGRowArithmetic.buyer w) % 576 = 78 ∧
        (c + 15 * CGRowArithmetic.buyer w) % 576 = 160 ∧
        (c + 16 * CGRowArithmetic.buyer w) % 576 = 242 ∧
        (c + 17 * CGRowArithmetic.buyer w) % 576 = 324 ∧
        (c + 18 * CGRowArithmetic.buyer w) % 576 = 406 ∧
        (c + 19 * CGRowArithmetic.buyer w) % 576 = 488 ∧
        (c + 20 * CGRowArithmetic.buyer w) % 576 = 570 ∧
        (c + 21 * CGRowArithmetic.buyer w) % 576 = 76 ∧
        (c + 22 * CGRowArithmetic.buyer w) % 576 = 158 ∧
        (c + 23 * CGRowArithmetic.buyer w) % 576 = 240 ∧
        (c + 24 * CGRowArithmetic.buyer w) % 576 = 322 ∧
        (c + 25 * CGRowArithmetic.buyer w) % 576 = 404 ∧
        (c + 26 * CGRowArithmetic.buyer w) % 576 = 486 ∧
        (c + 27 * CGRowArithmetic.buyer w) % 576 = 568 ∧
        (c + 28 * CGRowArithmetic.buyer w) % 576 = 74 ∧
        (c + 29 * CGRowArithmetic.buyer w) % 576 = 156 ∧
        (c + 30 * CGRowArithmetic.buyer w) % 576 = 238 ∧
        (c + 31 * CGRowArithmetic.buyer w) % 576 = 320 ∧
        (c + 32 * CGRowArithmetic.buyer w) % 576 = 402 ∧
        (c + 33 * CGRowArithmetic.buyer w) % 576 = 484 ∧
        (c + 34 * CGRowArithmetic.buyer w) % 576 = 566 ∧
        (c + 35 * CGRowArithmetic.buyer w) % 576 = 72 ∧
        (c + 36 * CGRowArithmetic.buyer w) % 576 = 154 ∧
        (c + 37 * CGRowArithmetic.buyer w) % 576 = 236 ∧
        (c + 38 * CGRowArithmetic.buyer w) % 576 = 318 ∧
        (c + 39 * CGRowArithmetic.buyer w) % 576 = 400 ∧
        (c + 40 * CGRowArithmetic.buyer w) % 576 = 482 ∧
        (c + 41 * CGRowArithmetic.buyer w) % 576 = 564 ∧
        (c + 42 * CGRowArithmetic.buyer w) % 576 = 70 ∧
        (c + 43 * CGRowArithmetic.buyer w) % 576 = 152 ∧
        (c + 44 * CGRowArithmetic.buyer w) % 576 = 234 ∧
        (c + 45 * CGRowArithmetic.buyer w) % 576 = 316 ∧
        (c + 46 * CGRowArithmetic.buyer w) % 576 = 398 ∧
        (c + 47 * CGRowArithmetic.buyer w) % 576 = 480 ∧
        (c + 48 * CGRowArithmetic.buyer w) % 576 = 562 ∧
        (c + 49 * CGRowArithmetic.buyer w) % 576 = 68 ∧
        (c + 50 * CGRowArithmetic.buyer w) % 576 = 150 ∧
        (c + 51 * CGRowArithmetic.buyer w) % 576 = 232 ∧
        (c + 52 * CGRowArithmetic.buyer w) % 576 = 314 ∧
        (c + 53 * CGRowArithmetic.buyer w) % 576 = 396 ∧
        (c + 54 * CGRowArithmetic.buyer w) % 576 = 478 ∧
        (c + 55 * CGRowArithmetic.buyer w) % 576 = 560 ∧
        (c + 56 * CGRowArithmetic.buyer w) % 576 = 66 ∧
        (c + 57 * CGRowArithmetic.buyer w) % 576 = 148 ∧
        (c + 58 * CGRowArithmetic.buyer w) % 576 = 230 ∧
        (c + 59 * CGRowArithmetic.buyer w) % 576 = 312 ∧
        (c + 60 * CGRowArithmetic.buyer w) % 576 = 394 ∧
        (c + 61 * CGRowArithmetic.buyer w) % 576 = 476 ∧
        (c + 62 * CGRowArithmetic.buyer w) % 576 = 558 ∧
        (c + 63 * CGRowArithmetic.buyer w) % 576 = 64 ∧
        (c + 64 * CGRowArithmetic.buyer w) % 576 = 146 ∧
        (c + 65 * CGRowArithmetic.buyer w) % 576 = 228 ∧
        (c + 66 * CGRowArithmetic.buyer w) % 576 = 310 ∧
        (c + 67 * CGRowArithmetic.buyer w) % 576 = 392 ∧
        (c + 68 * CGRowArithmetic.buyer w) % 576 = 474 ∧
        (c + 69 * CGRowArithmetic.buyer w) % 576 = 556 ∧
        (c + 70 * CGRowArithmetic.buyer w) % 576 = 62 ∧
        (c + 71 * CGRowArithmetic.buyer w) % 576 = 144 ∧
        (c + 72 * CGRowArithmetic.buyer w) % 576 = 226 ∧
        (c + 73 * CGRowArithmetic.buyer w) % 576 = 308 ∧
        (c + 74 * CGRowArithmetic.buyer w) % 576 = 390 ∧
        (c + 75 * CGRowArithmetic.buyer w) % 576 = 472 ∧
        (c + 76 * CGRowArithmetic.buyer w) % 576 = 554 ∧
        (c + 77 * CGRowArithmetic.buyer w) % 576 = 60 ∧
        (c + 78 * CGRowArithmetic.buyer w) % 576 = 142 ∧
        (c + 79 * CGRowArithmetic.buyer w) % 576 = 224 ∧
        (c + 80 * CGRowArithmetic.buyer w) % 576 = 306 ∧
        (c + 81 * CGRowArithmetic.buyer w) % 576 = 388 ∧
        (c + 82 * CGRowArithmetic.buyer w) % 576 = 470 ∧
        (c + 83 * CGRowArithmetic.buyer w) % 576 = 552) ∨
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
        c % 96 = 82 ∧
        CGRowArithmetic.buyer w % 96 = 82 ∧
        c % 192 = 82 ∧
        CGRowArithmetic.buyer w % 192 = 82 ∧
        c % 288 = 82 ∧
        CGRowArithmetic.buyer w % 288 = 82 ∧
        c % 144 = 82 ∧
        CGRowArithmetic.buyer w % 144 = 82 ∧
        c % 72 = 10 ∧
        CGRowArithmetic.buyer w % 72 = 10 ∧
        c % 36 = 10 ∧
        CGRowArithmetic.buyer w % 36 = 10 ∧
        c % 18 = 10 ∧
        CGRowArithmetic.buyer w % 18 = 10 ∧
        CGRowArithmetic.buyer w % 9 = 1 ∧
        (c - CGRowArithmetic.buyer w) % 576 = 0 ∧
        (c + CGRowArithmetic.buyer w) % 576 = 164 ∧
        (c * CGRowArithmetic.buyer w) % 576 = 388 ∧
        (c + 2 * CGRowArithmetic.buyer w) % 576 = 246 ∧
        (c + 3 * CGRowArithmetic.buyer w) % 576 = 328 ∧
        (c + 4 * CGRowArithmetic.buyer w) % 576 = 410 ∧
        (c + 5 * CGRowArithmetic.buyer w) % 576 = 492 ∧
        (c + 6 * CGRowArithmetic.buyer w) % 576 = 574 ∧
        (c + 7 * CGRowArithmetic.buyer w) % 576 = 80 ∧
        (c + 8 * CGRowArithmetic.buyer w) % 576 = 162 ∧
        (c + 9 * CGRowArithmetic.buyer w) % 576 = 244 ∧
        (c + 10 * CGRowArithmetic.buyer w) % 576 = 326 ∧
        (c + 11 * CGRowArithmetic.buyer w) % 576 = 408 ∧
        (c + 12 * CGRowArithmetic.buyer w) % 576 = 490 ∧
        (c + 13 * CGRowArithmetic.buyer w) % 576 = 572 ∧
        (c + 14 * CGRowArithmetic.buyer w) % 576 = 78 ∧
        (c + 15 * CGRowArithmetic.buyer w) % 576 = 160 ∧
        (c + 16 * CGRowArithmetic.buyer w) % 576 = 242 ∧
        (c + 17 * CGRowArithmetic.buyer w) % 576 = 324 ∧
        (c + 18 * CGRowArithmetic.buyer w) % 576 = 406 ∧
        (c + 19 * CGRowArithmetic.buyer w) % 576 = 488 ∧
        (c + 20 * CGRowArithmetic.buyer w) % 576 = 570 ∧
        (c + 21 * CGRowArithmetic.buyer w) % 576 = 76 ∧
        (c + 22 * CGRowArithmetic.buyer w) % 576 = 158 ∧
        (c + 23 * CGRowArithmetic.buyer w) % 576 = 240 ∧
        (c + 24 * CGRowArithmetic.buyer w) % 576 = 322 ∧
        (c + 25 * CGRowArithmetic.buyer w) % 576 = 404 ∧
        (c + 26 * CGRowArithmetic.buyer w) % 576 = 486 ∧
        (c + 27 * CGRowArithmetic.buyer w) % 576 = 568 ∧
        (c + 28 * CGRowArithmetic.buyer w) % 576 = 74 ∧
        (c + 29 * CGRowArithmetic.buyer w) % 576 = 156 ∧
        (c + 30 * CGRowArithmetic.buyer w) % 576 = 238 ∧
        (c + 31 * CGRowArithmetic.buyer w) % 576 = 320 ∧
        (c + 32 * CGRowArithmetic.buyer w) % 576 = 402 ∧
        (c + 33 * CGRowArithmetic.buyer w) % 576 = 484 ∧
        (c + 34 * CGRowArithmetic.buyer w) % 576 = 566 ∧
        (c + 35 * CGRowArithmetic.buyer w) % 576 = 72 ∧
        (c + 36 * CGRowArithmetic.buyer w) % 576 = 154 ∧
        (c + 37 * CGRowArithmetic.buyer w) % 576 = 236 ∧
        (c + 38 * CGRowArithmetic.buyer w) % 576 = 318 ∧
        (c + 39 * CGRowArithmetic.buyer w) % 576 = 400 ∧
        (c + 40 * CGRowArithmetic.buyer w) % 576 = 482 ∧
        (c + 41 * CGRowArithmetic.buyer w) % 576 = 564 ∧
        (c + 42 * CGRowArithmetic.buyer w) % 576 = 70 ∧
        (c + 43 * CGRowArithmetic.buyer w) % 576 = 152 ∧
        (c + 44 * CGRowArithmetic.buyer w) % 576 = 234 ∧
        (c + 45 * CGRowArithmetic.buyer w) % 576 = 316 ∧
        (c + 46 * CGRowArithmetic.buyer w) % 576 = 398 ∧
        (c + 47 * CGRowArithmetic.buyer w) % 576 = 480 ∧
        (c + 48 * CGRowArithmetic.buyer w) % 576 = 562 ∧
        (c + 49 * CGRowArithmetic.buyer w) % 576 = 68 ∧
        (c + 50 * CGRowArithmetic.buyer w) % 576 = 150 ∧
        (c + 51 * CGRowArithmetic.buyer w) % 576 = 232 ∧
        (c + 52 * CGRowArithmetic.buyer w) % 576 = 314 ∧
        (c + 53 * CGRowArithmetic.buyer w) % 576 = 396 ∧
        (c + 54 * CGRowArithmetic.buyer w) % 576 = 478 ∧
        (c + 55 * CGRowArithmetic.buyer w) % 576 = 560 ∧
        (c + 56 * CGRowArithmetic.buyer w) % 576 = 66 ∧
        (c + 57 * CGRowArithmetic.buyer w) % 576 = 148 ∧
        (c + 58 * CGRowArithmetic.buyer w) % 576 = 230 ∧
        (c + 59 * CGRowArithmetic.buyer w) % 576 = 312 ∧
        (c + 60 * CGRowArithmetic.buyer w) % 576 = 394 ∧
        (c + 61 * CGRowArithmetic.buyer w) % 576 = 476 ∧
        (c + 62 * CGRowArithmetic.buyer w) % 576 = 558 ∧
        (c + 63 * CGRowArithmetic.buyer w) % 576 = 64 ∧
        (c + 64 * CGRowArithmetic.buyer w) % 576 = 146 ∧
        (c + 65 * CGRowArithmetic.buyer w) % 576 = 228 ∧
        (c + 66 * CGRowArithmetic.buyer w) % 576 = 310 ∧
        (c + 67 * CGRowArithmetic.buyer w) % 576 = 392 ∧
        (c + 68 * CGRowArithmetic.buyer w) % 576 = 474 ∧
        (c + 69 * CGRowArithmetic.buyer w) % 576 = 556 ∧
        (c + 70 * CGRowArithmetic.buyer w) % 576 = 62 ∧
        (c + 71 * CGRowArithmetic.buyer w) % 576 = 144 ∧
        (c + 72 * CGRowArithmetic.buyer w) % 576 = 226 ∧
        (c + 73 * CGRowArithmetic.buyer w) % 576 = 308 ∧
        (c + 74 * CGRowArithmetic.buyer w) % 576 = 390 ∧
        (c + 75 * CGRowArithmetic.buyer w) % 576 = 472 ∧
        (c + 76 * CGRowArithmetic.buyer w) % 576 = 554 ∧
        (c + 77 * CGRowArithmetic.buyer w) % 576 = 60 ∧
        (c + 78 * CGRowArithmetic.buyer w) % 576 = 142 ∧
        (c + 79 * CGRowArithmetic.buyer w) % 576 = 224 ∧
        (c + 80 * CGRowArithmetic.buyer w) % 576 = 306 ∧
        (c + 81 * CGRowArithmetic.buyer w) % 576 = 388 ∧
        (c + 82 * CGRowArithmetic.buyer w) % 576 = 470 ∧
        (c + 83 * CGRowArithmetic.buyer w) % 576 = 552) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_signature_iff
        hit).1 h.1)))))

#print axioms sevenRow_c_add_eighty_three_buyer_mod_576
#print axioms not_cPlus83Buyer576_impossible
#print axioms ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus83B576SigRecovery
