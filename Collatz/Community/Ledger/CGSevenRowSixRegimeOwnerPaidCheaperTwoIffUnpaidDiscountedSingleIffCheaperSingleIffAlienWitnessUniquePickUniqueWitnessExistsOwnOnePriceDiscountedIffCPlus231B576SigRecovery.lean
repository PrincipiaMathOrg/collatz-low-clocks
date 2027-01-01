import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery
import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus229B576SigRecovery
import Collatz.Community.Ledger.CGWitnessQuotientUnique
import Collatz.Community.Ledger.CGWitnessPickUnique
import Collatz.Community.Ledger.CGSevenRowSixRegimeSplit
import Collatz.Community.Ledger.CGSevenRowIffFailure
import Collatz.Community.Ledger.CGSevenRowTerminal
import Collatz.Community.Ledger.CGSevenRowWitness
import Collatz.Community.Ledger.CGSixRowPriceIff
import Collatz.Community.Ledger.CGRowArithmetic

/-! Six-regime signature, c-plus-two-hundred-thirty-one-buyer mod 576 (n-2d3dd0019b). -/
namespace CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus231B576SigRecovery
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

/-- `(c + 231 * buyer w) % 576 = 16`, from `c % 576 = 82` and
`buyer w % 576 = 82`. -/
theorem sevenRow_c_add_two_hundred_thirty_one_buyer_mod_576 {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) :
    (c + 231 * CGRowArithmetic.buyer w) % 576 = 16 := by
  have hc := CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffTMod9C576SigRecovery.sevenRow_c_mod_576 hit
  have hb := CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffBuyerModSigRecovery.sevenRow_buyer_mod_576 hit
  omega
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
theorem collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_cPlus231Buyer576_signature_iff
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
      (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 ∧
      (c + 84 * CGRowArithmetic.buyer w) % 576 = 58 ∧
      (c + 85 * CGRowArithmetic.buyer w) % 576 = 140 ∧
      (c + 86 * CGRowArithmetic.buyer w) % 576 = 222 ∧
      (c + 87 * CGRowArithmetic.buyer w) % 576 = 304 ∧
      (c + 88 * CGRowArithmetic.buyer w) % 576 = 386 ∧
      (c + 89 * CGRowArithmetic.buyer w) % 576 = 468 ∧
      (c + 90 * CGRowArithmetic.buyer w) % 576 = 550 ∧
      (c + 91 * CGRowArithmetic.buyer w) % 576 = 56 ∧
      (c + 92 * CGRowArithmetic.buyer w) % 576 = 138 ∧
      (c + 93 * CGRowArithmetic.buyer w) % 576 = 220 ∧
      (c + 94 * CGRowArithmetic.buyer w) % 576 = 302 ∧
      (c + 95 * CGRowArithmetic.buyer w) % 576 = 384 ∧
      (c + 96 * CGRowArithmetic.buyer w) % 576 = 466 ∧
      (c + 97 * CGRowArithmetic.buyer w) % 576 = 548 ∧
      (c + 98 * CGRowArithmetic.buyer w) % 576 = 54 ∧
      (c + 99 * CGRowArithmetic.buyer w) % 576 = 136 ∧
      (c + 100 * CGRowArithmetic.buyer w) % 576 = 218 ∧
      (c + 101 * CGRowArithmetic.buyer w) % 576 = 300 ∧
      (c + 102 * CGRowArithmetic.buyer w) % 576 = 382 ∧
      (c + 103 * CGRowArithmetic.buyer w) % 576 = 464 ∧
      (c + 104 * CGRowArithmetic.buyer w) % 576 = 546 ∧
      (c + 105 * CGRowArithmetic.buyer w) % 576 = 52 ∧
      (c + 106 * CGRowArithmetic.buyer w) % 576 = 134 ∧
      (c + 107 * CGRowArithmetic.buyer w) % 576 = 216 ∧
      (c + 108 * CGRowArithmetic.buyer w) % 576 = 298 ∧
      (c + 109 * CGRowArithmetic.buyer w) % 576 = 380 ∧
      (c + 110 * CGRowArithmetic.buyer w) % 576 = 462 ∧
      (c + 111 * CGRowArithmetic.buyer w) % 576 = 544 ∧
      (c + 112 * CGRowArithmetic.buyer w) % 576 = 50 ∧
      (c + 113 * CGRowArithmetic.buyer w) % 576 = 132 ∧
      (c + 114 * CGRowArithmetic.buyer w) % 576 = 214 ∧
      (c + 115 * CGRowArithmetic.buyer w) % 576 = 296 ∧
      (c + 116 * CGRowArithmetic.buyer w) % 576 = 378 ∧
      (c + 117 * CGRowArithmetic.buyer w) % 576 = 460 ∧
      (c + 118 * CGRowArithmetic.buyer w) % 576 = 542 ∧
      (c + 119 * CGRowArithmetic.buyer w) % 576 = 48 ∧
      (c + 120 * CGRowArithmetic.buyer w) % 576 = 130 ∧
      (c + 121 * CGRowArithmetic.buyer w) % 576 = 212 ∧
      (c + 122 * CGRowArithmetic.buyer w) % 576 = 294 ∧
      (c + 123 * CGRowArithmetic.buyer w) % 576 = 376 ∧
      (c + 124 * CGRowArithmetic.buyer w) % 576 = 458 ∧
      (c + 125 * CGRowArithmetic.buyer w) % 576 = 540 ∧
      (c + 126 * CGRowArithmetic.buyer w) % 576 = 46 ∧
      (c + 127 * CGRowArithmetic.buyer w) % 576 = 128 ∧
      (c + 128 * CGRowArithmetic.buyer w) % 576 = 210 ∧
      (c + 129 * CGRowArithmetic.buyer w) % 576 = 292 ∧
      (c + 130 * CGRowArithmetic.buyer w) % 576 = 374 ∧
      (c + 131 * CGRowArithmetic.buyer w) % 576 = 456 ∧
      (c + 132 * CGRowArithmetic.buyer w) % 576 = 538 ∧
      (c + 133 * CGRowArithmetic.buyer w) % 576 = 44 ∧
      (c + 134 * CGRowArithmetic.buyer w) % 576 = 126 ∧
      (c + 135 * CGRowArithmetic.buyer w) % 576 = 208 ∧
      (c + 136 * CGRowArithmetic.buyer w) % 576 = 290 ∧
      (c + 137 * CGRowArithmetic.buyer w) % 576 = 372 ∧
      (c + 138 * CGRowArithmetic.buyer w) % 576 = 454 ∧
      (c + 139 * CGRowArithmetic.buyer w) % 576 = 536 ∧
      (c + 140 * CGRowArithmetic.buyer w) % 576 = 42 ∧
      (c + 141 * CGRowArithmetic.buyer w) % 576 = 124 ∧
      (c + 142 * CGRowArithmetic.buyer w) % 576 = 206 ∧
      (c + 143 * CGRowArithmetic.buyer w) % 576 = 288 ∧
      (c + 144 * CGRowArithmetic.buyer w) % 576 = 370 ∧
      (c + 145 * CGRowArithmetic.buyer w) % 576 = 452 ∧
      (c + 146 * CGRowArithmetic.buyer w) % 576 = 534 ∧
      (c + 147 * CGRowArithmetic.buyer w) % 576 = 40 ∧
      (c + 148 * CGRowArithmetic.buyer w) % 576 = 122 ∧
      (c + 149 * CGRowArithmetic.buyer w) % 576 = 204 ∧
      (c + 150 * CGRowArithmetic.buyer w) % 576 = 286 ∧
      (c + 151 * CGRowArithmetic.buyer w) % 576 = 368 ∧
      (c + 152 * CGRowArithmetic.buyer w) % 576 = 450 ∧
      (c + 153 * CGRowArithmetic.buyer w) % 576 = 532 ∧
      (c + 154 * CGRowArithmetic.buyer w) % 576 = 38 ∧
      (c + 155 * CGRowArithmetic.buyer w) % 576 = 120 ∧
      (c + 156 * CGRowArithmetic.buyer w) % 576 = 202 ∧
      (c + 157 * CGRowArithmetic.buyer w) % 576 = 284 ∧
      (c + 158 * CGRowArithmetic.buyer w) % 576 = 366 ∧
      (c + 159 * CGRowArithmetic.buyer w) % 576 = 448 ∧
      (c + 160 * CGRowArithmetic.buyer w) % 576 = 530 ∧
      (c + 161 * CGRowArithmetic.buyer w) % 576 = 36 ∧
      (c + 162 * CGRowArithmetic.buyer w) % 576 = 118 ∧
      (c + 163 * CGRowArithmetic.buyer w) % 576 = 200 ∧
      (c + 164 * CGRowArithmetic.buyer w) % 576 = 282 ∧
      (c + 165 * CGRowArithmetic.buyer w) % 576 = 364 ∧
      (c + 166 * CGRowArithmetic.buyer w) % 576 = 446 ∧
      (c + 167 * CGRowArithmetic.buyer w) % 576 = 528 ∧
      (c + 168 * CGRowArithmetic.buyer w) % 576 = 34 ∧
      (c + 169 * CGRowArithmetic.buyer w) % 576 = 116 ∧
      (c + 170 * CGRowArithmetic.buyer w) % 576 = 198 ∧
      (c + 171 * CGRowArithmetic.buyer w) % 576 = 280 ∧
      (c + 172 * CGRowArithmetic.buyer w) % 576 = 362 ∧
      (c + 173 * CGRowArithmetic.buyer w) % 576 = 444 ∧
      (c + 174 * CGRowArithmetic.buyer w) % 576 = 526 ∧
      (c + 175 * CGRowArithmetic.buyer w) % 576 = 32 ∧
      (c + 176 * CGRowArithmetic.buyer w) % 576 = 114 ∧
      (c + 177 * CGRowArithmetic.buyer w) % 576 = 196 ∧
      (c + 178 * CGRowArithmetic.buyer w) % 576 = 278 ∧
      (c + 179 * CGRowArithmetic.buyer w) % 576 = 360 ∧
      (c + 180 * CGRowArithmetic.buyer w) % 576 = 442 ∧
      (c + 181 * CGRowArithmetic.buyer w) % 576 = 524 ∧
      (c + 182 * CGRowArithmetic.buyer w) % 576 = 30 ∧
      (c + 183 * CGRowArithmetic.buyer w) % 576 = 112 ∧
      (c + 184 * CGRowArithmetic.buyer w) % 576 = 194 ∧
      (c + 185 * CGRowArithmetic.buyer w) % 576 = 276 ∧
      (c + 186 * CGRowArithmetic.buyer w) % 576 = 358 ∧
      (c + 187 * CGRowArithmetic.buyer w) % 576 = 440 ∧
      (c + 188 * CGRowArithmetic.buyer w) % 576 = 522 ∧
      (c + 189 * CGRowArithmetic.buyer w) % 576 = 28 ∧
      (c + 190 * CGRowArithmetic.buyer w) % 576 = 110 ∧
      (c + 191 * CGRowArithmetic.buyer w) % 576 = 192 ∧
      (c + 192 * CGRowArithmetic.buyer w) % 576 = 274 ∧
      (c + 193 * CGRowArithmetic.buyer w) % 576 = 356 ∧
      (c + 194 * CGRowArithmetic.buyer w) % 576 = 438 ∧
      (c + 195 * CGRowArithmetic.buyer w) % 576 = 520 ∧
      (c + 196 * CGRowArithmetic.buyer w) % 576 = 26 ∧
      (c + 197 * CGRowArithmetic.buyer w) % 576 = 108 ∧
      (c + 198 * CGRowArithmetic.buyer w) % 576 = 190 ∧
      (c + 199 * CGRowArithmetic.buyer w) % 576 = 272 ∧
      (c + 200 * CGRowArithmetic.buyer w) % 576 = 354 ∧
      (c + 201 * CGRowArithmetic.buyer w) % 576 = 436 ∧
      (c + 202 * CGRowArithmetic.buyer w) % 576 = 518 ∧
      (c + 203 * CGRowArithmetic.buyer w) % 576 = 24 ∧
      (c + 204 * CGRowArithmetic.buyer w) % 576 = 106 ∧
      (c + 205 * CGRowArithmetic.buyer w) % 576 = 188 ∧
      (c + 206 * CGRowArithmetic.buyer w) % 576 = 270 ∧
      (c + 207 * CGRowArithmetic.buyer w) % 576 = 352 ∧
      (c + 208 * CGRowArithmetic.buyer w) % 576 = 434 ∧
      (c + 209 * CGRowArithmetic.buyer w) % 576 = 516 ∧
      (c + 210 * CGRowArithmetic.buyer w) % 576 = 22 ∧
      (c + 211 * CGRowArithmetic.buyer w) % 576 = 104 ∧
      (c + 212 * CGRowArithmetic.buyer w) % 576 = 186 ∧
      (c + 213 * CGRowArithmetic.buyer w) % 576 = 268 ∧
      (c + 214 * CGRowArithmetic.buyer w) % 576 = 350 ∧
      (c + 215 * CGRowArithmetic.buyer w) % 576 = 432 ∧
      (c + 216 * CGRowArithmetic.buyer w) % 576 = 514 ∧
      (c + 217 * CGRowArithmetic.buyer w) % 576 = 20 ∧
      (c + 218 * CGRowArithmetic.buyer w) % 576 = 102 ∧
      (c + 219 * CGRowArithmetic.buyer w) % 576 = 184 ∧
      (c + 220 * CGRowArithmetic.buyer w) % 576 = 266 ∧
      (c + 221 * CGRowArithmetic.buyer w) % 576 = 348 ∧
      (c + 222 * CGRowArithmetic.buyer w) % 576 = 430 ∧
      (c + 223 * CGRowArithmetic.buyer w) % 576 = 512 ∧
      (c + 224 * CGRowArithmetic.buyer w) % 576 = 18 ∧
      (c + 225 * CGRowArithmetic.buyer w) % 576 = 100 ∧
      (c + 226 * CGRowArithmetic.buyer w) % 576 = 182 ∧
      (c + 227 * CGRowArithmetic.buyer w) % 576 = 264 ∧
      (c + 228 * CGRowArithmetic.buyer w) % 576 = 346 ∧
      (c + 229 * CGRowArithmetic.buyer w) % 576 = 428 ∧
      (c + 230 * CGRowArithmetic.buyer w) % 576 = 510 ∧
      (c + 231 * CGRowArithmetic.buyer w) % 576 = 16 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_signature_iff
        hit).1 h
    have hlin := sevenRow_c_add_two_hundred_thirty_one_buyer_mod_576 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hlin⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202, h203, h204, h205, h206, h207, h208, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, h220, h221, h222, h223, h224, h225, h226, h227, h228, h229, h230, h231, h232, h233, h234, h235, h236, h237, h238, h239, h240, h241, h242, h243, h244, h245, h246, h247, h248, h249, h250, h251, h252, h253, h254, h255, h256, h257, h258, h259, h260, h261, h262, h263, h264, h265, h266, h267, h268, h269, h270, h271, h272, h273, h274, h275, h276, h277, h278, h279, h280, h281, h282, h283, h284, h285, h286, h287, h288, h289, h290, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202, h203, h204, h205, h206, h207, h208, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, h220, h221, h222, h223, h224, h225, h226, h227, h228, h229, h230, h231, h232, h233, h234, h235, h236, h237, h238, h239, h240, h241, h242, h243, h244, h245, h246, h247, h248, h249, h250, h251, h252, h253, h254, h255, h256, h257, h258, h259, h260, h261, h262, h263, h264, h265, h266, h267, h268, h269, h270, h271, h272, h273, h274, h275, h276, h277, h278, h279, h280, h281, h282, h283, h284, h285, h286, h287, h288, h289, h290⟩
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
theorem collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_cPlus231Buyer576_signature_iff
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
      (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 ∧
      (c + 84 * CGRowArithmetic.buyer w) % 576 = 58 ∧
      (c + 85 * CGRowArithmetic.buyer w) % 576 = 140 ∧
      (c + 86 * CGRowArithmetic.buyer w) % 576 = 222 ∧
      (c + 87 * CGRowArithmetic.buyer w) % 576 = 304 ∧
      (c + 88 * CGRowArithmetic.buyer w) % 576 = 386 ∧
      (c + 89 * CGRowArithmetic.buyer w) % 576 = 468 ∧
      (c + 90 * CGRowArithmetic.buyer w) % 576 = 550 ∧
      (c + 91 * CGRowArithmetic.buyer w) % 576 = 56 ∧
      (c + 92 * CGRowArithmetic.buyer w) % 576 = 138 ∧
      (c + 93 * CGRowArithmetic.buyer w) % 576 = 220 ∧
      (c + 94 * CGRowArithmetic.buyer w) % 576 = 302 ∧
      (c + 95 * CGRowArithmetic.buyer w) % 576 = 384 ∧
      (c + 96 * CGRowArithmetic.buyer w) % 576 = 466 ∧
      (c + 97 * CGRowArithmetic.buyer w) % 576 = 548 ∧
      (c + 98 * CGRowArithmetic.buyer w) % 576 = 54 ∧
      (c + 99 * CGRowArithmetic.buyer w) % 576 = 136 ∧
      (c + 100 * CGRowArithmetic.buyer w) % 576 = 218 ∧
      (c + 101 * CGRowArithmetic.buyer w) % 576 = 300 ∧
      (c + 102 * CGRowArithmetic.buyer w) % 576 = 382 ∧
      (c + 103 * CGRowArithmetic.buyer w) % 576 = 464 ∧
      (c + 104 * CGRowArithmetic.buyer w) % 576 = 546 ∧
      (c + 105 * CGRowArithmetic.buyer w) % 576 = 52 ∧
      (c + 106 * CGRowArithmetic.buyer w) % 576 = 134 ∧
      (c + 107 * CGRowArithmetic.buyer w) % 576 = 216 ∧
      (c + 108 * CGRowArithmetic.buyer w) % 576 = 298 ∧
      (c + 109 * CGRowArithmetic.buyer w) % 576 = 380 ∧
      (c + 110 * CGRowArithmetic.buyer w) % 576 = 462 ∧
      (c + 111 * CGRowArithmetic.buyer w) % 576 = 544 ∧
      (c + 112 * CGRowArithmetic.buyer w) % 576 = 50 ∧
      (c + 113 * CGRowArithmetic.buyer w) % 576 = 132 ∧
      (c + 114 * CGRowArithmetic.buyer w) % 576 = 214 ∧
      (c + 115 * CGRowArithmetic.buyer w) % 576 = 296 ∧
      (c + 116 * CGRowArithmetic.buyer w) % 576 = 378 ∧
      (c + 117 * CGRowArithmetic.buyer w) % 576 = 460 ∧
      (c + 118 * CGRowArithmetic.buyer w) % 576 = 542 ∧
      (c + 119 * CGRowArithmetic.buyer w) % 576 = 48 ∧
      (c + 120 * CGRowArithmetic.buyer w) % 576 = 130 ∧
      (c + 121 * CGRowArithmetic.buyer w) % 576 = 212 ∧
      (c + 122 * CGRowArithmetic.buyer w) % 576 = 294 ∧
      (c + 123 * CGRowArithmetic.buyer w) % 576 = 376 ∧
      (c + 124 * CGRowArithmetic.buyer w) % 576 = 458 ∧
      (c + 125 * CGRowArithmetic.buyer w) % 576 = 540 ∧
      (c + 126 * CGRowArithmetic.buyer w) % 576 = 46 ∧
      (c + 127 * CGRowArithmetic.buyer w) % 576 = 128 ∧
      (c + 128 * CGRowArithmetic.buyer w) % 576 = 210 ∧
      (c + 129 * CGRowArithmetic.buyer w) % 576 = 292 ∧
      (c + 130 * CGRowArithmetic.buyer w) % 576 = 374 ∧
      (c + 131 * CGRowArithmetic.buyer w) % 576 = 456 ∧
      (c + 132 * CGRowArithmetic.buyer w) % 576 = 538 ∧
      (c + 133 * CGRowArithmetic.buyer w) % 576 = 44 ∧
      (c + 134 * CGRowArithmetic.buyer w) % 576 = 126 ∧
      (c + 135 * CGRowArithmetic.buyer w) % 576 = 208 ∧
      (c + 136 * CGRowArithmetic.buyer w) % 576 = 290 ∧
      (c + 137 * CGRowArithmetic.buyer w) % 576 = 372 ∧
      (c + 138 * CGRowArithmetic.buyer w) % 576 = 454 ∧
      (c + 139 * CGRowArithmetic.buyer w) % 576 = 536 ∧
      (c + 140 * CGRowArithmetic.buyer w) % 576 = 42 ∧
      (c + 141 * CGRowArithmetic.buyer w) % 576 = 124 ∧
      (c + 142 * CGRowArithmetic.buyer w) % 576 = 206 ∧
      (c + 143 * CGRowArithmetic.buyer w) % 576 = 288 ∧
      (c + 144 * CGRowArithmetic.buyer w) % 576 = 370 ∧
      (c + 145 * CGRowArithmetic.buyer w) % 576 = 452 ∧
      (c + 146 * CGRowArithmetic.buyer w) % 576 = 534 ∧
      (c + 147 * CGRowArithmetic.buyer w) % 576 = 40 ∧
      (c + 148 * CGRowArithmetic.buyer w) % 576 = 122 ∧
      (c + 149 * CGRowArithmetic.buyer w) % 576 = 204 ∧
      (c + 150 * CGRowArithmetic.buyer w) % 576 = 286 ∧
      (c + 151 * CGRowArithmetic.buyer w) % 576 = 368 ∧
      (c + 152 * CGRowArithmetic.buyer w) % 576 = 450 ∧
      (c + 153 * CGRowArithmetic.buyer w) % 576 = 532 ∧
      (c + 154 * CGRowArithmetic.buyer w) % 576 = 38 ∧
      (c + 155 * CGRowArithmetic.buyer w) % 576 = 120 ∧
      (c + 156 * CGRowArithmetic.buyer w) % 576 = 202 ∧
      (c + 157 * CGRowArithmetic.buyer w) % 576 = 284 ∧
      (c + 158 * CGRowArithmetic.buyer w) % 576 = 366 ∧
      (c + 159 * CGRowArithmetic.buyer w) % 576 = 448 ∧
      (c + 160 * CGRowArithmetic.buyer w) % 576 = 530 ∧
      (c + 161 * CGRowArithmetic.buyer w) % 576 = 36 ∧
      (c + 162 * CGRowArithmetic.buyer w) % 576 = 118 ∧
      (c + 163 * CGRowArithmetic.buyer w) % 576 = 200 ∧
      (c + 164 * CGRowArithmetic.buyer w) % 576 = 282 ∧
      (c + 165 * CGRowArithmetic.buyer w) % 576 = 364 ∧
      (c + 166 * CGRowArithmetic.buyer w) % 576 = 446 ∧
      (c + 167 * CGRowArithmetic.buyer w) % 576 = 528 ∧
      (c + 168 * CGRowArithmetic.buyer w) % 576 = 34 ∧
      (c + 169 * CGRowArithmetic.buyer w) % 576 = 116 ∧
      (c + 170 * CGRowArithmetic.buyer w) % 576 = 198 ∧
      (c + 171 * CGRowArithmetic.buyer w) % 576 = 280 ∧
      (c + 172 * CGRowArithmetic.buyer w) % 576 = 362 ∧
      (c + 173 * CGRowArithmetic.buyer w) % 576 = 444 ∧
      (c + 174 * CGRowArithmetic.buyer w) % 576 = 526 ∧
      (c + 175 * CGRowArithmetic.buyer w) % 576 = 32 ∧
      (c + 176 * CGRowArithmetic.buyer w) % 576 = 114 ∧
      (c + 177 * CGRowArithmetic.buyer w) % 576 = 196 ∧
      (c + 178 * CGRowArithmetic.buyer w) % 576 = 278 ∧
      (c + 179 * CGRowArithmetic.buyer w) % 576 = 360 ∧
      (c + 180 * CGRowArithmetic.buyer w) % 576 = 442 ∧
      (c + 181 * CGRowArithmetic.buyer w) % 576 = 524 ∧
      (c + 182 * CGRowArithmetic.buyer w) % 576 = 30 ∧
      (c + 183 * CGRowArithmetic.buyer w) % 576 = 112 ∧
      (c + 184 * CGRowArithmetic.buyer w) % 576 = 194 ∧
      (c + 185 * CGRowArithmetic.buyer w) % 576 = 276 ∧
      (c + 186 * CGRowArithmetic.buyer w) % 576 = 358 ∧
      (c + 187 * CGRowArithmetic.buyer w) % 576 = 440 ∧
      (c + 188 * CGRowArithmetic.buyer w) % 576 = 522 ∧
      (c + 189 * CGRowArithmetic.buyer w) % 576 = 28 ∧
      (c + 190 * CGRowArithmetic.buyer w) % 576 = 110 ∧
      (c + 191 * CGRowArithmetic.buyer w) % 576 = 192 ∧
      (c + 192 * CGRowArithmetic.buyer w) % 576 = 274 ∧
      (c + 193 * CGRowArithmetic.buyer w) % 576 = 356 ∧
      (c + 194 * CGRowArithmetic.buyer w) % 576 = 438 ∧
      (c + 195 * CGRowArithmetic.buyer w) % 576 = 520 ∧
      (c + 196 * CGRowArithmetic.buyer w) % 576 = 26 ∧
      (c + 197 * CGRowArithmetic.buyer w) % 576 = 108 ∧
      (c + 198 * CGRowArithmetic.buyer w) % 576 = 190 ∧
      (c + 199 * CGRowArithmetic.buyer w) % 576 = 272 ∧
      (c + 200 * CGRowArithmetic.buyer w) % 576 = 354 ∧
      (c + 201 * CGRowArithmetic.buyer w) % 576 = 436 ∧
      (c + 202 * CGRowArithmetic.buyer w) % 576 = 518 ∧
      (c + 203 * CGRowArithmetic.buyer w) % 576 = 24 ∧
      (c + 204 * CGRowArithmetic.buyer w) % 576 = 106 ∧
      (c + 205 * CGRowArithmetic.buyer w) % 576 = 188 ∧
      (c + 206 * CGRowArithmetic.buyer w) % 576 = 270 ∧
      (c + 207 * CGRowArithmetic.buyer w) % 576 = 352 ∧
      (c + 208 * CGRowArithmetic.buyer w) % 576 = 434 ∧
      (c + 209 * CGRowArithmetic.buyer w) % 576 = 516 ∧
      (c + 210 * CGRowArithmetic.buyer w) % 576 = 22 ∧
      (c + 211 * CGRowArithmetic.buyer w) % 576 = 104 ∧
      (c + 212 * CGRowArithmetic.buyer w) % 576 = 186 ∧
      (c + 213 * CGRowArithmetic.buyer w) % 576 = 268 ∧
      (c + 214 * CGRowArithmetic.buyer w) % 576 = 350 ∧
      (c + 215 * CGRowArithmetic.buyer w) % 576 = 432 ∧
      (c + 216 * CGRowArithmetic.buyer w) % 576 = 514 ∧
      (c + 217 * CGRowArithmetic.buyer w) % 576 = 20 ∧
      (c + 218 * CGRowArithmetic.buyer w) % 576 = 102 ∧
      (c + 219 * CGRowArithmetic.buyer w) % 576 = 184 ∧
      (c + 220 * CGRowArithmetic.buyer w) % 576 = 266 ∧
      (c + 221 * CGRowArithmetic.buyer w) % 576 = 348 ∧
      (c + 222 * CGRowArithmetic.buyer w) % 576 = 430 ∧
      (c + 223 * CGRowArithmetic.buyer w) % 576 = 512 ∧
      (c + 224 * CGRowArithmetic.buyer w) % 576 = 18 ∧
      (c + 225 * CGRowArithmetic.buyer w) % 576 = 100 ∧
      (c + 226 * CGRowArithmetic.buyer w) % 576 = 182 ∧
      (c + 227 * CGRowArithmetic.buyer w) % 576 = 264 ∧
      (c + 228 * CGRowArithmetic.buyer w) % 576 = 346 ∧
      (c + 229 * CGRowArithmetic.buyer w) % 576 = 428 ∧
      (c + 230 * CGRowArithmetic.buyer w) % 576 = 510 ∧
      (c + 231 * CGRowArithmetic.buyer w) % 576 = 16 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_signature_iff
        hit).1 h
    have hlin := sevenRow_c_add_two_hundred_thirty_one_buyer_mod_576 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hlin⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202, h203, h204, h205, h206, h207, h208, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, h220, h221, h222, h223, h224, h225, h226, h227, h228, h229, h230, h231, h232, h233, h234, h235, h236, h237, h238, h239, h240, h241, h242, h243, h244, h245, h246, h247, h248, h249, h250, h251, h252, h253, h254, h255, h256, h257, h258, h259, h260, h261, h262, h263, h264, h265, h266, h267, h268, h269, h270, h271, h272, h273, h274, h275, h276, h277, h278, h279, h280, h281, h282, h283, h284, h285, h286, h287, h288, h289, h290, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202, h203, h204, h205, h206, h207, h208, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, h220, h221, h222, h223, h224, h225, h226, h227, h228, h229, h230, h231, h232, h233, h234, h235, h236, h237, h238, h239, h240, h241, h242, h243, h244, h245, h246, h247, h248, h249, h250, h251, h252, h253, h254, h255, h256, h257, h258, h259, h260, h261, h262, h263, h264, h265, h266, h267, h268, h269, h270, h271, h272, h273, h274, h275, h276, h277, h278, h279, h280, h281, h282, h283, h284, h285, h286, h287, h288, h289, h290⟩
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
theorem residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_cPlus231Buyer576_signature_iff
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
      (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 ∧
      (c + 84 * CGRowArithmetic.buyer w) % 576 = 58 ∧
      (c + 85 * CGRowArithmetic.buyer w) % 576 = 140 ∧
      (c + 86 * CGRowArithmetic.buyer w) % 576 = 222 ∧
      (c + 87 * CGRowArithmetic.buyer w) % 576 = 304 ∧
      (c + 88 * CGRowArithmetic.buyer w) % 576 = 386 ∧
      (c + 89 * CGRowArithmetic.buyer w) % 576 = 468 ∧
      (c + 90 * CGRowArithmetic.buyer w) % 576 = 550 ∧
      (c + 91 * CGRowArithmetic.buyer w) % 576 = 56 ∧
      (c + 92 * CGRowArithmetic.buyer w) % 576 = 138 ∧
      (c + 93 * CGRowArithmetic.buyer w) % 576 = 220 ∧
      (c + 94 * CGRowArithmetic.buyer w) % 576 = 302 ∧
      (c + 95 * CGRowArithmetic.buyer w) % 576 = 384 ∧
      (c + 96 * CGRowArithmetic.buyer w) % 576 = 466 ∧
      (c + 97 * CGRowArithmetic.buyer w) % 576 = 548 ∧
      (c + 98 * CGRowArithmetic.buyer w) % 576 = 54 ∧
      (c + 99 * CGRowArithmetic.buyer w) % 576 = 136 ∧
      (c + 100 * CGRowArithmetic.buyer w) % 576 = 218 ∧
      (c + 101 * CGRowArithmetic.buyer w) % 576 = 300 ∧
      (c + 102 * CGRowArithmetic.buyer w) % 576 = 382 ∧
      (c + 103 * CGRowArithmetic.buyer w) % 576 = 464 ∧
      (c + 104 * CGRowArithmetic.buyer w) % 576 = 546 ∧
      (c + 105 * CGRowArithmetic.buyer w) % 576 = 52 ∧
      (c + 106 * CGRowArithmetic.buyer w) % 576 = 134 ∧
      (c + 107 * CGRowArithmetic.buyer w) % 576 = 216 ∧
      (c + 108 * CGRowArithmetic.buyer w) % 576 = 298 ∧
      (c + 109 * CGRowArithmetic.buyer w) % 576 = 380 ∧
      (c + 110 * CGRowArithmetic.buyer w) % 576 = 462 ∧
      (c + 111 * CGRowArithmetic.buyer w) % 576 = 544 ∧
      (c + 112 * CGRowArithmetic.buyer w) % 576 = 50 ∧
      (c + 113 * CGRowArithmetic.buyer w) % 576 = 132 ∧
      (c + 114 * CGRowArithmetic.buyer w) % 576 = 214 ∧
      (c + 115 * CGRowArithmetic.buyer w) % 576 = 296 ∧
      (c + 116 * CGRowArithmetic.buyer w) % 576 = 378 ∧
      (c + 117 * CGRowArithmetic.buyer w) % 576 = 460 ∧
      (c + 118 * CGRowArithmetic.buyer w) % 576 = 542 ∧
      (c + 119 * CGRowArithmetic.buyer w) % 576 = 48 ∧
      (c + 120 * CGRowArithmetic.buyer w) % 576 = 130 ∧
      (c + 121 * CGRowArithmetic.buyer w) % 576 = 212 ∧
      (c + 122 * CGRowArithmetic.buyer w) % 576 = 294 ∧
      (c + 123 * CGRowArithmetic.buyer w) % 576 = 376 ∧
      (c + 124 * CGRowArithmetic.buyer w) % 576 = 458 ∧
      (c + 125 * CGRowArithmetic.buyer w) % 576 = 540 ∧
      (c + 126 * CGRowArithmetic.buyer w) % 576 = 46 ∧
      (c + 127 * CGRowArithmetic.buyer w) % 576 = 128 ∧
      (c + 128 * CGRowArithmetic.buyer w) % 576 = 210 ∧
      (c + 129 * CGRowArithmetic.buyer w) % 576 = 292 ∧
      (c + 130 * CGRowArithmetic.buyer w) % 576 = 374 ∧
      (c + 131 * CGRowArithmetic.buyer w) % 576 = 456 ∧
      (c + 132 * CGRowArithmetic.buyer w) % 576 = 538 ∧
      (c + 133 * CGRowArithmetic.buyer w) % 576 = 44 ∧
      (c + 134 * CGRowArithmetic.buyer w) % 576 = 126 ∧
      (c + 135 * CGRowArithmetic.buyer w) % 576 = 208 ∧
      (c + 136 * CGRowArithmetic.buyer w) % 576 = 290 ∧
      (c + 137 * CGRowArithmetic.buyer w) % 576 = 372 ∧
      (c + 138 * CGRowArithmetic.buyer w) % 576 = 454 ∧
      (c + 139 * CGRowArithmetic.buyer w) % 576 = 536 ∧
      (c + 140 * CGRowArithmetic.buyer w) % 576 = 42 ∧
      (c + 141 * CGRowArithmetic.buyer w) % 576 = 124 ∧
      (c + 142 * CGRowArithmetic.buyer w) % 576 = 206 ∧
      (c + 143 * CGRowArithmetic.buyer w) % 576 = 288 ∧
      (c + 144 * CGRowArithmetic.buyer w) % 576 = 370 ∧
      (c + 145 * CGRowArithmetic.buyer w) % 576 = 452 ∧
      (c + 146 * CGRowArithmetic.buyer w) % 576 = 534 ∧
      (c + 147 * CGRowArithmetic.buyer w) % 576 = 40 ∧
      (c + 148 * CGRowArithmetic.buyer w) % 576 = 122 ∧
      (c + 149 * CGRowArithmetic.buyer w) % 576 = 204 ∧
      (c + 150 * CGRowArithmetic.buyer w) % 576 = 286 ∧
      (c + 151 * CGRowArithmetic.buyer w) % 576 = 368 ∧
      (c + 152 * CGRowArithmetic.buyer w) % 576 = 450 ∧
      (c + 153 * CGRowArithmetic.buyer w) % 576 = 532 ∧
      (c + 154 * CGRowArithmetic.buyer w) % 576 = 38 ∧
      (c + 155 * CGRowArithmetic.buyer w) % 576 = 120 ∧
      (c + 156 * CGRowArithmetic.buyer w) % 576 = 202 ∧
      (c + 157 * CGRowArithmetic.buyer w) % 576 = 284 ∧
      (c + 158 * CGRowArithmetic.buyer w) % 576 = 366 ∧
      (c + 159 * CGRowArithmetic.buyer w) % 576 = 448 ∧
      (c + 160 * CGRowArithmetic.buyer w) % 576 = 530 ∧
      (c + 161 * CGRowArithmetic.buyer w) % 576 = 36 ∧
      (c + 162 * CGRowArithmetic.buyer w) % 576 = 118 ∧
      (c + 163 * CGRowArithmetic.buyer w) % 576 = 200 ∧
      (c + 164 * CGRowArithmetic.buyer w) % 576 = 282 ∧
      (c + 165 * CGRowArithmetic.buyer w) % 576 = 364 ∧
      (c + 166 * CGRowArithmetic.buyer w) % 576 = 446 ∧
      (c + 167 * CGRowArithmetic.buyer w) % 576 = 528 ∧
      (c + 168 * CGRowArithmetic.buyer w) % 576 = 34 ∧
      (c + 169 * CGRowArithmetic.buyer w) % 576 = 116 ∧
      (c + 170 * CGRowArithmetic.buyer w) % 576 = 198 ∧
      (c + 171 * CGRowArithmetic.buyer w) % 576 = 280 ∧
      (c + 172 * CGRowArithmetic.buyer w) % 576 = 362 ∧
      (c + 173 * CGRowArithmetic.buyer w) % 576 = 444 ∧
      (c + 174 * CGRowArithmetic.buyer w) % 576 = 526 ∧
      (c + 175 * CGRowArithmetic.buyer w) % 576 = 32 ∧
      (c + 176 * CGRowArithmetic.buyer w) % 576 = 114 ∧
      (c + 177 * CGRowArithmetic.buyer w) % 576 = 196 ∧
      (c + 178 * CGRowArithmetic.buyer w) % 576 = 278 ∧
      (c + 179 * CGRowArithmetic.buyer w) % 576 = 360 ∧
      (c + 180 * CGRowArithmetic.buyer w) % 576 = 442 ∧
      (c + 181 * CGRowArithmetic.buyer w) % 576 = 524 ∧
      (c + 182 * CGRowArithmetic.buyer w) % 576 = 30 ∧
      (c + 183 * CGRowArithmetic.buyer w) % 576 = 112 ∧
      (c + 184 * CGRowArithmetic.buyer w) % 576 = 194 ∧
      (c + 185 * CGRowArithmetic.buyer w) % 576 = 276 ∧
      (c + 186 * CGRowArithmetic.buyer w) % 576 = 358 ∧
      (c + 187 * CGRowArithmetic.buyer w) % 576 = 440 ∧
      (c + 188 * CGRowArithmetic.buyer w) % 576 = 522 ∧
      (c + 189 * CGRowArithmetic.buyer w) % 576 = 28 ∧
      (c + 190 * CGRowArithmetic.buyer w) % 576 = 110 ∧
      (c + 191 * CGRowArithmetic.buyer w) % 576 = 192 ∧
      (c + 192 * CGRowArithmetic.buyer w) % 576 = 274 ∧
      (c + 193 * CGRowArithmetic.buyer w) % 576 = 356 ∧
      (c + 194 * CGRowArithmetic.buyer w) % 576 = 438 ∧
      (c + 195 * CGRowArithmetic.buyer w) % 576 = 520 ∧
      (c + 196 * CGRowArithmetic.buyer w) % 576 = 26 ∧
      (c + 197 * CGRowArithmetic.buyer w) % 576 = 108 ∧
      (c + 198 * CGRowArithmetic.buyer w) % 576 = 190 ∧
      (c + 199 * CGRowArithmetic.buyer w) % 576 = 272 ∧
      (c + 200 * CGRowArithmetic.buyer w) % 576 = 354 ∧
      (c + 201 * CGRowArithmetic.buyer w) % 576 = 436 ∧
      (c + 202 * CGRowArithmetic.buyer w) % 576 = 518 ∧
      (c + 203 * CGRowArithmetic.buyer w) % 576 = 24 ∧
      (c + 204 * CGRowArithmetic.buyer w) % 576 = 106 ∧
      (c + 205 * CGRowArithmetic.buyer w) % 576 = 188 ∧
      (c + 206 * CGRowArithmetic.buyer w) % 576 = 270 ∧
      (c + 207 * CGRowArithmetic.buyer w) % 576 = 352 ∧
      (c + 208 * CGRowArithmetic.buyer w) % 576 = 434 ∧
      (c + 209 * CGRowArithmetic.buyer w) % 576 = 516 ∧
      (c + 210 * CGRowArithmetic.buyer w) % 576 = 22 ∧
      (c + 211 * CGRowArithmetic.buyer w) % 576 = 104 ∧
      (c + 212 * CGRowArithmetic.buyer w) % 576 = 186 ∧
      (c + 213 * CGRowArithmetic.buyer w) % 576 = 268 ∧
      (c + 214 * CGRowArithmetic.buyer w) % 576 = 350 ∧
      (c + 215 * CGRowArithmetic.buyer w) % 576 = 432 ∧
      (c + 216 * CGRowArithmetic.buyer w) % 576 = 514 ∧
      (c + 217 * CGRowArithmetic.buyer w) % 576 = 20 ∧
      (c + 218 * CGRowArithmetic.buyer w) % 576 = 102 ∧
      (c + 219 * CGRowArithmetic.buyer w) % 576 = 184 ∧
      (c + 220 * CGRowArithmetic.buyer w) % 576 = 266 ∧
      (c + 221 * CGRowArithmetic.buyer w) % 576 = 348 ∧
      (c + 222 * CGRowArithmetic.buyer w) % 576 = 430 ∧
      (c + 223 * CGRowArithmetic.buyer w) % 576 = 512 ∧
      (c + 224 * CGRowArithmetic.buyer w) % 576 = 18 ∧
      (c + 225 * CGRowArithmetic.buyer w) % 576 = 100 ∧
      (c + 226 * CGRowArithmetic.buyer w) % 576 = 182 ∧
      (c + 227 * CGRowArithmetic.buyer w) % 576 = 264 ∧
      (c + 228 * CGRowArithmetic.buyer w) % 576 = 346 ∧
      (c + 229 * CGRowArithmetic.buyer w) % 576 = 428 ∧
      (c + 230 * CGRowArithmetic.buyer w) % 576 = 510 ∧
      (c + 231 * CGRowArithmetic.buyer w) % 576 = 16 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_signature_iff
        hit).1 h
    have hlin := sevenRow_c_add_two_hundred_thirty_one_buyer_mod_576 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hlin⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202, h203, h204, h205, h206, h207, h208, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, h220, h221, h222, h223, h224, h225, h226, h227, h228, h229, h230, h231, h232, h233, h234, h235, h236, h237, h238, h239, h240, h241, h242, h243, h244, h245, h246, h247, h248, h249, h250, h251, h252, h253, h254, h255, h256, h257, h258, h259, h260, h261, h262, h263, h264, h265, h266, h267, h268, h269, h270, h271, h272, h273, h274, h275, h276, h277, h278, h279, h280, h281, h282, h283, h284, h285, h286, h287, h288, h289, h290, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202, h203, h204, h205, h206, h207, h208, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, h220, h221, h222, h223, h224, h225, h226, h227, h228, h229, h230, h231, h232, h233, h234, h235, h236, h237, h238, h239, h240, h241, h242, h243, h244, h245, h246, h247, h248, h249, h250, h251, h252, h253, h254, h255, h256, h257, h258, h259, h260, h261, h262, h263, h264, h265, h266, h267, h268, h269, h270, h271, h272, h273, h274, h275, h276, h277, h278, h279, h280, h281, h282, h283, h284, h285, h286, h287, h288, h289, h290⟩
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
theorem residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_cPlus231Buyer576_signature_iff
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
      (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 ∧
      (c + 84 * CGRowArithmetic.buyer w) % 576 = 58 ∧
      (c + 85 * CGRowArithmetic.buyer w) % 576 = 140 ∧
      (c + 86 * CGRowArithmetic.buyer w) % 576 = 222 ∧
      (c + 87 * CGRowArithmetic.buyer w) % 576 = 304 ∧
      (c + 88 * CGRowArithmetic.buyer w) % 576 = 386 ∧
      (c + 89 * CGRowArithmetic.buyer w) % 576 = 468 ∧
      (c + 90 * CGRowArithmetic.buyer w) % 576 = 550 ∧
      (c + 91 * CGRowArithmetic.buyer w) % 576 = 56 ∧
      (c + 92 * CGRowArithmetic.buyer w) % 576 = 138 ∧
      (c + 93 * CGRowArithmetic.buyer w) % 576 = 220 ∧
      (c + 94 * CGRowArithmetic.buyer w) % 576 = 302 ∧
      (c + 95 * CGRowArithmetic.buyer w) % 576 = 384 ∧
      (c + 96 * CGRowArithmetic.buyer w) % 576 = 466 ∧
      (c + 97 * CGRowArithmetic.buyer w) % 576 = 548 ∧
      (c + 98 * CGRowArithmetic.buyer w) % 576 = 54 ∧
      (c + 99 * CGRowArithmetic.buyer w) % 576 = 136 ∧
      (c + 100 * CGRowArithmetic.buyer w) % 576 = 218 ∧
      (c + 101 * CGRowArithmetic.buyer w) % 576 = 300 ∧
      (c + 102 * CGRowArithmetic.buyer w) % 576 = 382 ∧
      (c + 103 * CGRowArithmetic.buyer w) % 576 = 464 ∧
      (c + 104 * CGRowArithmetic.buyer w) % 576 = 546 ∧
      (c + 105 * CGRowArithmetic.buyer w) % 576 = 52 ∧
      (c + 106 * CGRowArithmetic.buyer w) % 576 = 134 ∧
      (c + 107 * CGRowArithmetic.buyer w) % 576 = 216 ∧
      (c + 108 * CGRowArithmetic.buyer w) % 576 = 298 ∧
      (c + 109 * CGRowArithmetic.buyer w) % 576 = 380 ∧
      (c + 110 * CGRowArithmetic.buyer w) % 576 = 462 ∧
      (c + 111 * CGRowArithmetic.buyer w) % 576 = 544 ∧
      (c + 112 * CGRowArithmetic.buyer w) % 576 = 50 ∧
      (c + 113 * CGRowArithmetic.buyer w) % 576 = 132 ∧
      (c + 114 * CGRowArithmetic.buyer w) % 576 = 214 ∧
      (c + 115 * CGRowArithmetic.buyer w) % 576 = 296 ∧
      (c + 116 * CGRowArithmetic.buyer w) % 576 = 378 ∧
      (c + 117 * CGRowArithmetic.buyer w) % 576 = 460 ∧
      (c + 118 * CGRowArithmetic.buyer w) % 576 = 542 ∧
      (c + 119 * CGRowArithmetic.buyer w) % 576 = 48 ∧
      (c + 120 * CGRowArithmetic.buyer w) % 576 = 130 ∧
      (c + 121 * CGRowArithmetic.buyer w) % 576 = 212 ∧
      (c + 122 * CGRowArithmetic.buyer w) % 576 = 294 ∧
      (c + 123 * CGRowArithmetic.buyer w) % 576 = 376 ∧
      (c + 124 * CGRowArithmetic.buyer w) % 576 = 458 ∧
      (c + 125 * CGRowArithmetic.buyer w) % 576 = 540 ∧
      (c + 126 * CGRowArithmetic.buyer w) % 576 = 46 ∧
      (c + 127 * CGRowArithmetic.buyer w) % 576 = 128 ∧
      (c + 128 * CGRowArithmetic.buyer w) % 576 = 210 ∧
      (c + 129 * CGRowArithmetic.buyer w) % 576 = 292 ∧
      (c + 130 * CGRowArithmetic.buyer w) % 576 = 374 ∧
      (c + 131 * CGRowArithmetic.buyer w) % 576 = 456 ∧
      (c + 132 * CGRowArithmetic.buyer w) % 576 = 538 ∧
      (c + 133 * CGRowArithmetic.buyer w) % 576 = 44 ∧
      (c + 134 * CGRowArithmetic.buyer w) % 576 = 126 ∧
      (c + 135 * CGRowArithmetic.buyer w) % 576 = 208 ∧
      (c + 136 * CGRowArithmetic.buyer w) % 576 = 290 ∧
      (c + 137 * CGRowArithmetic.buyer w) % 576 = 372 ∧
      (c + 138 * CGRowArithmetic.buyer w) % 576 = 454 ∧
      (c + 139 * CGRowArithmetic.buyer w) % 576 = 536 ∧
      (c + 140 * CGRowArithmetic.buyer w) % 576 = 42 ∧
      (c + 141 * CGRowArithmetic.buyer w) % 576 = 124 ∧
      (c + 142 * CGRowArithmetic.buyer w) % 576 = 206 ∧
      (c + 143 * CGRowArithmetic.buyer w) % 576 = 288 ∧
      (c + 144 * CGRowArithmetic.buyer w) % 576 = 370 ∧
      (c + 145 * CGRowArithmetic.buyer w) % 576 = 452 ∧
      (c + 146 * CGRowArithmetic.buyer w) % 576 = 534 ∧
      (c + 147 * CGRowArithmetic.buyer w) % 576 = 40 ∧
      (c + 148 * CGRowArithmetic.buyer w) % 576 = 122 ∧
      (c + 149 * CGRowArithmetic.buyer w) % 576 = 204 ∧
      (c + 150 * CGRowArithmetic.buyer w) % 576 = 286 ∧
      (c + 151 * CGRowArithmetic.buyer w) % 576 = 368 ∧
      (c + 152 * CGRowArithmetic.buyer w) % 576 = 450 ∧
      (c + 153 * CGRowArithmetic.buyer w) % 576 = 532 ∧
      (c + 154 * CGRowArithmetic.buyer w) % 576 = 38 ∧
      (c + 155 * CGRowArithmetic.buyer w) % 576 = 120 ∧
      (c + 156 * CGRowArithmetic.buyer w) % 576 = 202 ∧
      (c + 157 * CGRowArithmetic.buyer w) % 576 = 284 ∧
      (c + 158 * CGRowArithmetic.buyer w) % 576 = 366 ∧
      (c + 159 * CGRowArithmetic.buyer w) % 576 = 448 ∧
      (c + 160 * CGRowArithmetic.buyer w) % 576 = 530 ∧
      (c + 161 * CGRowArithmetic.buyer w) % 576 = 36 ∧
      (c + 162 * CGRowArithmetic.buyer w) % 576 = 118 ∧
      (c + 163 * CGRowArithmetic.buyer w) % 576 = 200 ∧
      (c + 164 * CGRowArithmetic.buyer w) % 576 = 282 ∧
      (c + 165 * CGRowArithmetic.buyer w) % 576 = 364 ∧
      (c + 166 * CGRowArithmetic.buyer w) % 576 = 446 ∧
      (c + 167 * CGRowArithmetic.buyer w) % 576 = 528 ∧
      (c + 168 * CGRowArithmetic.buyer w) % 576 = 34 ∧
      (c + 169 * CGRowArithmetic.buyer w) % 576 = 116 ∧
      (c + 170 * CGRowArithmetic.buyer w) % 576 = 198 ∧
      (c + 171 * CGRowArithmetic.buyer w) % 576 = 280 ∧
      (c + 172 * CGRowArithmetic.buyer w) % 576 = 362 ∧
      (c + 173 * CGRowArithmetic.buyer w) % 576 = 444 ∧
      (c + 174 * CGRowArithmetic.buyer w) % 576 = 526 ∧
      (c + 175 * CGRowArithmetic.buyer w) % 576 = 32 ∧
      (c + 176 * CGRowArithmetic.buyer w) % 576 = 114 ∧
      (c + 177 * CGRowArithmetic.buyer w) % 576 = 196 ∧
      (c + 178 * CGRowArithmetic.buyer w) % 576 = 278 ∧
      (c + 179 * CGRowArithmetic.buyer w) % 576 = 360 ∧
      (c + 180 * CGRowArithmetic.buyer w) % 576 = 442 ∧
      (c + 181 * CGRowArithmetic.buyer w) % 576 = 524 ∧
      (c + 182 * CGRowArithmetic.buyer w) % 576 = 30 ∧
      (c + 183 * CGRowArithmetic.buyer w) % 576 = 112 ∧
      (c + 184 * CGRowArithmetic.buyer w) % 576 = 194 ∧
      (c + 185 * CGRowArithmetic.buyer w) % 576 = 276 ∧
      (c + 186 * CGRowArithmetic.buyer w) % 576 = 358 ∧
      (c + 187 * CGRowArithmetic.buyer w) % 576 = 440 ∧
      (c + 188 * CGRowArithmetic.buyer w) % 576 = 522 ∧
      (c + 189 * CGRowArithmetic.buyer w) % 576 = 28 ∧
      (c + 190 * CGRowArithmetic.buyer w) % 576 = 110 ∧
      (c + 191 * CGRowArithmetic.buyer w) % 576 = 192 ∧
      (c + 192 * CGRowArithmetic.buyer w) % 576 = 274 ∧
      (c + 193 * CGRowArithmetic.buyer w) % 576 = 356 ∧
      (c + 194 * CGRowArithmetic.buyer w) % 576 = 438 ∧
      (c + 195 * CGRowArithmetic.buyer w) % 576 = 520 ∧
      (c + 196 * CGRowArithmetic.buyer w) % 576 = 26 ∧
      (c + 197 * CGRowArithmetic.buyer w) % 576 = 108 ∧
      (c + 198 * CGRowArithmetic.buyer w) % 576 = 190 ∧
      (c + 199 * CGRowArithmetic.buyer w) % 576 = 272 ∧
      (c + 200 * CGRowArithmetic.buyer w) % 576 = 354 ∧
      (c + 201 * CGRowArithmetic.buyer w) % 576 = 436 ∧
      (c + 202 * CGRowArithmetic.buyer w) % 576 = 518 ∧
      (c + 203 * CGRowArithmetic.buyer w) % 576 = 24 ∧
      (c + 204 * CGRowArithmetic.buyer w) % 576 = 106 ∧
      (c + 205 * CGRowArithmetic.buyer w) % 576 = 188 ∧
      (c + 206 * CGRowArithmetic.buyer w) % 576 = 270 ∧
      (c + 207 * CGRowArithmetic.buyer w) % 576 = 352 ∧
      (c + 208 * CGRowArithmetic.buyer w) % 576 = 434 ∧
      (c + 209 * CGRowArithmetic.buyer w) % 576 = 516 ∧
      (c + 210 * CGRowArithmetic.buyer w) % 576 = 22 ∧
      (c + 211 * CGRowArithmetic.buyer w) % 576 = 104 ∧
      (c + 212 * CGRowArithmetic.buyer w) % 576 = 186 ∧
      (c + 213 * CGRowArithmetic.buyer w) % 576 = 268 ∧
      (c + 214 * CGRowArithmetic.buyer w) % 576 = 350 ∧
      (c + 215 * CGRowArithmetic.buyer w) % 576 = 432 ∧
      (c + 216 * CGRowArithmetic.buyer w) % 576 = 514 ∧
      (c + 217 * CGRowArithmetic.buyer w) % 576 = 20 ∧
      (c + 218 * CGRowArithmetic.buyer w) % 576 = 102 ∧
      (c + 219 * CGRowArithmetic.buyer w) % 576 = 184 ∧
      (c + 220 * CGRowArithmetic.buyer w) % 576 = 266 ∧
      (c + 221 * CGRowArithmetic.buyer w) % 576 = 348 ∧
      (c + 222 * CGRowArithmetic.buyer w) % 576 = 430 ∧
      (c + 223 * CGRowArithmetic.buyer w) % 576 = 512 ∧
      (c + 224 * CGRowArithmetic.buyer w) % 576 = 18 ∧
      (c + 225 * CGRowArithmetic.buyer w) % 576 = 100 ∧
      (c + 226 * CGRowArithmetic.buyer w) % 576 = 182 ∧
      (c + 227 * CGRowArithmetic.buyer w) % 576 = 264 ∧
      (c + 228 * CGRowArithmetic.buyer w) % 576 = 346 ∧
      (c + 229 * CGRowArithmetic.buyer w) % 576 = 428 ∧
      (c + 230 * CGRowArithmetic.buyer w) % 576 = 510 ∧
      (c + 231 * CGRowArithmetic.buyer w) % 576 = 16 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_signature_iff
        hit).1 h
    have hlin := sevenRow_c_add_two_hundred_thirty_one_buyer_mod_576 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hlin⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202, h203, h204, h205, h206, h207, h208, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, h220, h221, h222, h223, h224, h225, h226, h227, h228, h229, h230, h231, h232, h233, h234, h235, h236, h237, h238, h239, h240, h241, h242, h243, h244, h245, h246, h247, h248, h249, h250, h251, h252, h253, h254, h255, h256, h257, h258, h259, h260, h261, h262, h263, h264, h265, h266, h267, h268, h269, h270, h271, h272, h273, h274, h275, h276, h277, h278, h279, h280, h281, h282, h283, h284, h285, h286, h287, h288, h289, h290, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202, h203, h204, h205, h206, h207, h208, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, h220, h221, h222, h223, h224, h225, h226, h227, h228, h229, h230, h231, h232, h233, h234, h235, h236, h237, h238, h239, h240, h241, h242, h243, h244, h245, h246, h247, h248, h249, h250, h251, h252, h253, h254, h255, h256, h257, h258, h259, h260, h261, h262, h263, h264, h265, h266, h267, h268, h269, h270, h271, h272, h273, h274, h275, h276, h277, h278, h279, h280, h281, h282, h283, h284, h285, h286, h287, h288, h289, h290⟩
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
theorem residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_cPlus231Buyer576_signature_iff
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
      (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 ∧
      (c + 84 * CGRowArithmetic.buyer w) % 576 = 58 ∧
      (c + 85 * CGRowArithmetic.buyer w) % 576 = 140 ∧
      (c + 86 * CGRowArithmetic.buyer w) % 576 = 222 ∧
      (c + 87 * CGRowArithmetic.buyer w) % 576 = 304 ∧
      (c + 88 * CGRowArithmetic.buyer w) % 576 = 386 ∧
      (c + 89 * CGRowArithmetic.buyer w) % 576 = 468 ∧
      (c + 90 * CGRowArithmetic.buyer w) % 576 = 550 ∧
      (c + 91 * CGRowArithmetic.buyer w) % 576 = 56 ∧
      (c + 92 * CGRowArithmetic.buyer w) % 576 = 138 ∧
      (c + 93 * CGRowArithmetic.buyer w) % 576 = 220 ∧
      (c + 94 * CGRowArithmetic.buyer w) % 576 = 302 ∧
      (c + 95 * CGRowArithmetic.buyer w) % 576 = 384 ∧
      (c + 96 * CGRowArithmetic.buyer w) % 576 = 466 ∧
      (c + 97 * CGRowArithmetic.buyer w) % 576 = 548 ∧
      (c + 98 * CGRowArithmetic.buyer w) % 576 = 54 ∧
      (c + 99 * CGRowArithmetic.buyer w) % 576 = 136 ∧
      (c + 100 * CGRowArithmetic.buyer w) % 576 = 218 ∧
      (c + 101 * CGRowArithmetic.buyer w) % 576 = 300 ∧
      (c + 102 * CGRowArithmetic.buyer w) % 576 = 382 ∧
      (c + 103 * CGRowArithmetic.buyer w) % 576 = 464 ∧
      (c + 104 * CGRowArithmetic.buyer w) % 576 = 546 ∧
      (c + 105 * CGRowArithmetic.buyer w) % 576 = 52 ∧
      (c + 106 * CGRowArithmetic.buyer w) % 576 = 134 ∧
      (c + 107 * CGRowArithmetic.buyer w) % 576 = 216 ∧
      (c + 108 * CGRowArithmetic.buyer w) % 576 = 298 ∧
      (c + 109 * CGRowArithmetic.buyer w) % 576 = 380 ∧
      (c + 110 * CGRowArithmetic.buyer w) % 576 = 462 ∧
      (c + 111 * CGRowArithmetic.buyer w) % 576 = 544 ∧
      (c + 112 * CGRowArithmetic.buyer w) % 576 = 50 ∧
      (c + 113 * CGRowArithmetic.buyer w) % 576 = 132 ∧
      (c + 114 * CGRowArithmetic.buyer w) % 576 = 214 ∧
      (c + 115 * CGRowArithmetic.buyer w) % 576 = 296 ∧
      (c + 116 * CGRowArithmetic.buyer w) % 576 = 378 ∧
      (c + 117 * CGRowArithmetic.buyer w) % 576 = 460 ∧
      (c + 118 * CGRowArithmetic.buyer w) % 576 = 542 ∧
      (c + 119 * CGRowArithmetic.buyer w) % 576 = 48 ∧
      (c + 120 * CGRowArithmetic.buyer w) % 576 = 130 ∧
      (c + 121 * CGRowArithmetic.buyer w) % 576 = 212 ∧
      (c + 122 * CGRowArithmetic.buyer w) % 576 = 294 ∧
      (c + 123 * CGRowArithmetic.buyer w) % 576 = 376 ∧
      (c + 124 * CGRowArithmetic.buyer w) % 576 = 458 ∧
      (c + 125 * CGRowArithmetic.buyer w) % 576 = 540 ∧
      (c + 126 * CGRowArithmetic.buyer w) % 576 = 46 ∧
      (c + 127 * CGRowArithmetic.buyer w) % 576 = 128 ∧
      (c + 128 * CGRowArithmetic.buyer w) % 576 = 210 ∧
      (c + 129 * CGRowArithmetic.buyer w) % 576 = 292 ∧
      (c + 130 * CGRowArithmetic.buyer w) % 576 = 374 ∧
      (c + 131 * CGRowArithmetic.buyer w) % 576 = 456 ∧
      (c + 132 * CGRowArithmetic.buyer w) % 576 = 538 ∧
      (c + 133 * CGRowArithmetic.buyer w) % 576 = 44 ∧
      (c + 134 * CGRowArithmetic.buyer w) % 576 = 126 ∧
      (c + 135 * CGRowArithmetic.buyer w) % 576 = 208 ∧
      (c + 136 * CGRowArithmetic.buyer w) % 576 = 290 ∧
      (c + 137 * CGRowArithmetic.buyer w) % 576 = 372 ∧
      (c + 138 * CGRowArithmetic.buyer w) % 576 = 454 ∧
      (c + 139 * CGRowArithmetic.buyer w) % 576 = 536 ∧
      (c + 140 * CGRowArithmetic.buyer w) % 576 = 42 ∧
      (c + 141 * CGRowArithmetic.buyer w) % 576 = 124 ∧
      (c + 142 * CGRowArithmetic.buyer w) % 576 = 206 ∧
      (c + 143 * CGRowArithmetic.buyer w) % 576 = 288 ∧
      (c + 144 * CGRowArithmetic.buyer w) % 576 = 370 ∧
      (c + 145 * CGRowArithmetic.buyer w) % 576 = 452 ∧
      (c + 146 * CGRowArithmetic.buyer w) % 576 = 534 ∧
      (c + 147 * CGRowArithmetic.buyer w) % 576 = 40 ∧
      (c + 148 * CGRowArithmetic.buyer w) % 576 = 122 ∧
      (c + 149 * CGRowArithmetic.buyer w) % 576 = 204 ∧
      (c + 150 * CGRowArithmetic.buyer w) % 576 = 286 ∧
      (c + 151 * CGRowArithmetic.buyer w) % 576 = 368 ∧
      (c + 152 * CGRowArithmetic.buyer w) % 576 = 450 ∧
      (c + 153 * CGRowArithmetic.buyer w) % 576 = 532 ∧
      (c + 154 * CGRowArithmetic.buyer w) % 576 = 38 ∧
      (c + 155 * CGRowArithmetic.buyer w) % 576 = 120 ∧
      (c + 156 * CGRowArithmetic.buyer w) % 576 = 202 ∧
      (c + 157 * CGRowArithmetic.buyer w) % 576 = 284 ∧
      (c + 158 * CGRowArithmetic.buyer w) % 576 = 366 ∧
      (c + 159 * CGRowArithmetic.buyer w) % 576 = 448 ∧
      (c + 160 * CGRowArithmetic.buyer w) % 576 = 530 ∧
      (c + 161 * CGRowArithmetic.buyer w) % 576 = 36 ∧
      (c + 162 * CGRowArithmetic.buyer w) % 576 = 118 ∧
      (c + 163 * CGRowArithmetic.buyer w) % 576 = 200 ∧
      (c + 164 * CGRowArithmetic.buyer w) % 576 = 282 ∧
      (c + 165 * CGRowArithmetic.buyer w) % 576 = 364 ∧
      (c + 166 * CGRowArithmetic.buyer w) % 576 = 446 ∧
      (c + 167 * CGRowArithmetic.buyer w) % 576 = 528 ∧
      (c + 168 * CGRowArithmetic.buyer w) % 576 = 34 ∧
      (c + 169 * CGRowArithmetic.buyer w) % 576 = 116 ∧
      (c + 170 * CGRowArithmetic.buyer w) % 576 = 198 ∧
      (c + 171 * CGRowArithmetic.buyer w) % 576 = 280 ∧
      (c + 172 * CGRowArithmetic.buyer w) % 576 = 362 ∧
      (c + 173 * CGRowArithmetic.buyer w) % 576 = 444 ∧
      (c + 174 * CGRowArithmetic.buyer w) % 576 = 526 ∧
      (c + 175 * CGRowArithmetic.buyer w) % 576 = 32 ∧
      (c + 176 * CGRowArithmetic.buyer w) % 576 = 114 ∧
      (c + 177 * CGRowArithmetic.buyer w) % 576 = 196 ∧
      (c + 178 * CGRowArithmetic.buyer w) % 576 = 278 ∧
      (c + 179 * CGRowArithmetic.buyer w) % 576 = 360 ∧
      (c + 180 * CGRowArithmetic.buyer w) % 576 = 442 ∧
      (c + 181 * CGRowArithmetic.buyer w) % 576 = 524 ∧
      (c + 182 * CGRowArithmetic.buyer w) % 576 = 30 ∧
      (c + 183 * CGRowArithmetic.buyer w) % 576 = 112 ∧
      (c + 184 * CGRowArithmetic.buyer w) % 576 = 194 ∧
      (c + 185 * CGRowArithmetic.buyer w) % 576 = 276 ∧
      (c + 186 * CGRowArithmetic.buyer w) % 576 = 358 ∧
      (c + 187 * CGRowArithmetic.buyer w) % 576 = 440 ∧
      (c + 188 * CGRowArithmetic.buyer w) % 576 = 522 ∧
      (c + 189 * CGRowArithmetic.buyer w) % 576 = 28 ∧
      (c + 190 * CGRowArithmetic.buyer w) % 576 = 110 ∧
      (c + 191 * CGRowArithmetic.buyer w) % 576 = 192 ∧
      (c + 192 * CGRowArithmetic.buyer w) % 576 = 274 ∧
      (c + 193 * CGRowArithmetic.buyer w) % 576 = 356 ∧
      (c + 194 * CGRowArithmetic.buyer w) % 576 = 438 ∧
      (c + 195 * CGRowArithmetic.buyer w) % 576 = 520 ∧
      (c + 196 * CGRowArithmetic.buyer w) % 576 = 26 ∧
      (c + 197 * CGRowArithmetic.buyer w) % 576 = 108 ∧
      (c + 198 * CGRowArithmetic.buyer w) % 576 = 190 ∧
      (c + 199 * CGRowArithmetic.buyer w) % 576 = 272 ∧
      (c + 200 * CGRowArithmetic.buyer w) % 576 = 354 ∧
      (c + 201 * CGRowArithmetic.buyer w) % 576 = 436 ∧
      (c + 202 * CGRowArithmetic.buyer w) % 576 = 518 ∧
      (c + 203 * CGRowArithmetic.buyer w) % 576 = 24 ∧
      (c + 204 * CGRowArithmetic.buyer w) % 576 = 106 ∧
      (c + 205 * CGRowArithmetic.buyer w) % 576 = 188 ∧
      (c + 206 * CGRowArithmetic.buyer w) % 576 = 270 ∧
      (c + 207 * CGRowArithmetic.buyer w) % 576 = 352 ∧
      (c + 208 * CGRowArithmetic.buyer w) % 576 = 434 ∧
      (c + 209 * CGRowArithmetic.buyer w) % 576 = 516 ∧
      (c + 210 * CGRowArithmetic.buyer w) % 576 = 22 ∧
      (c + 211 * CGRowArithmetic.buyer w) % 576 = 104 ∧
      (c + 212 * CGRowArithmetic.buyer w) % 576 = 186 ∧
      (c + 213 * CGRowArithmetic.buyer w) % 576 = 268 ∧
      (c + 214 * CGRowArithmetic.buyer w) % 576 = 350 ∧
      (c + 215 * CGRowArithmetic.buyer w) % 576 = 432 ∧
      (c + 216 * CGRowArithmetic.buyer w) % 576 = 514 ∧
      (c + 217 * CGRowArithmetic.buyer w) % 576 = 20 ∧
      (c + 218 * CGRowArithmetic.buyer w) % 576 = 102 ∧
      (c + 219 * CGRowArithmetic.buyer w) % 576 = 184 ∧
      (c + 220 * CGRowArithmetic.buyer w) % 576 = 266 ∧
      (c + 221 * CGRowArithmetic.buyer w) % 576 = 348 ∧
      (c + 222 * CGRowArithmetic.buyer w) % 576 = 430 ∧
      (c + 223 * CGRowArithmetic.buyer w) % 576 = 512 ∧
      (c + 224 * CGRowArithmetic.buyer w) % 576 = 18 ∧
      (c + 225 * CGRowArithmetic.buyer w) % 576 = 100 ∧
      (c + 226 * CGRowArithmetic.buyer w) % 576 = 182 ∧
      (c + 227 * CGRowArithmetic.buyer w) % 576 = 264 ∧
      (c + 228 * CGRowArithmetic.buyer w) % 576 = 346 ∧
      (c + 229 * CGRowArithmetic.buyer w) % 576 = 428 ∧
      (c + 230 * CGRowArithmetic.buyer w) % 576 = 510 ∧
      (c + 231 * CGRowArithmetic.buyer w) % 576 = 16 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_signature_iff
        hit).1 h
    have hlin := sevenRow_c_add_two_hundred_thirty_one_buyer_mod_576 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hlin⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202, h203, h204, h205, h206, h207, h208, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, h220, h221, h222, h223, h224, h225, h226, h227, h228, h229, h230, h231, h232, h233, h234, h235, h236, h237, h238, h239, h240, h241, h242, h243, h244, h245, h246, h247, h248, h249, h250, h251, h252, h253, h254, h255, h256, h257, h258, h259, h260, h261, h262, h263, h264, h265, h266, h267, h268, h269, h270, h271, h272, h273, h274, h275, h276, h277, h278, h279, h280, h281, h282, h283, h284, h285, h286, h287, h288, h289, h290, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202, h203, h204, h205, h206, h207, h208, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, h220, h221, h222, h223, h224, h225, h226, h227, h228, h229, h230, h231, h232, h233, h234, h235, h236, h237, h238, h239, h240, h241, h242, h243, h244, h245, h246, h247, h248, h249, h250, h251, h252, h253, h254, h255, h256, h257, h258, h259, h260, h261, h262, h263, h264, h265, h266, h267, h268, h269, h270, h271, h272, h273, h274, h275, h276, h277, h278, h279, h280, h281, h282, h283, h284, h285, h286, h287, h288, h289, h290⟩
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
theorem residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_cPlus231Buyer576_signature_iff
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
      (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 ∧
      (c + 84 * CGRowArithmetic.buyer w) % 576 = 58 ∧
      (c + 85 * CGRowArithmetic.buyer w) % 576 = 140 ∧
      (c + 86 * CGRowArithmetic.buyer w) % 576 = 222 ∧
      (c + 87 * CGRowArithmetic.buyer w) % 576 = 304 ∧
      (c + 88 * CGRowArithmetic.buyer w) % 576 = 386 ∧
      (c + 89 * CGRowArithmetic.buyer w) % 576 = 468 ∧
      (c + 90 * CGRowArithmetic.buyer w) % 576 = 550 ∧
      (c + 91 * CGRowArithmetic.buyer w) % 576 = 56 ∧
      (c + 92 * CGRowArithmetic.buyer w) % 576 = 138 ∧
      (c + 93 * CGRowArithmetic.buyer w) % 576 = 220 ∧
      (c + 94 * CGRowArithmetic.buyer w) % 576 = 302 ∧
      (c + 95 * CGRowArithmetic.buyer w) % 576 = 384 ∧
      (c + 96 * CGRowArithmetic.buyer w) % 576 = 466 ∧
      (c + 97 * CGRowArithmetic.buyer w) % 576 = 548 ∧
      (c + 98 * CGRowArithmetic.buyer w) % 576 = 54 ∧
      (c + 99 * CGRowArithmetic.buyer w) % 576 = 136 ∧
      (c + 100 * CGRowArithmetic.buyer w) % 576 = 218 ∧
      (c + 101 * CGRowArithmetic.buyer w) % 576 = 300 ∧
      (c + 102 * CGRowArithmetic.buyer w) % 576 = 382 ∧
      (c + 103 * CGRowArithmetic.buyer w) % 576 = 464 ∧
      (c + 104 * CGRowArithmetic.buyer w) % 576 = 546 ∧
      (c + 105 * CGRowArithmetic.buyer w) % 576 = 52 ∧
      (c + 106 * CGRowArithmetic.buyer w) % 576 = 134 ∧
      (c + 107 * CGRowArithmetic.buyer w) % 576 = 216 ∧
      (c + 108 * CGRowArithmetic.buyer w) % 576 = 298 ∧
      (c + 109 * CGRowArithmetic.buyer w) % 576 = 380 ∧
      (c + 110 * CGRowArithmetic.buyer w) % 576 = 462 ∧
      (c + 111 * CGRowArithmetic.buyer w) % 576 = 544 ∧
      (c + 112 * CGRowArithmetic.buyer w) % 576 = 50 ∧
      (c + 113 * CGRowArithmetic.buyer w) % 576 = 132 ∧
      (c + 114 * CGRowArithmetic.buyer w) % 576 = 214 ∧
      (c + 115 * CGRowArithmetic.buyer w) % 576 = 296 ∧
      (c + 116 * CGRowArithmetic.buyer w) % 576 = 378 ∧
      (c + 117 * CGRowArithmetic.buyer w) % 576 = 460 ∧
      (c + 118 * CGRowArithmetic.buyer w) % 576 = 542 ∧
      (c + 119 * CGRowArithmetic.buyer w) % 576 = 48 ∧
      (c + 120 * CGRowArithmetic.buyer w) % 576 = 130 ∧
      (c + 121 * CGRowArithmetic.buyer w) % 576 = 212 ∧
      (c + 122 * CGRowArithmetic.buyer w) % 576 = 294 ∧
      (c + 123 * CGRowArithmetic.buyer w) % 576 = 376 ∧
      (c + 124 * CGRowArithmetic.buyer w) % 576 = 458 ∧
      (c + 125 * CGRowArithmetic.buyer w) % 576 = 540 ∧
      (c + 126 * CGRowArithmetic.buyer w) % 576 = 46 ∧
      (c + 127 * CGRowArithmetic.buyer w) % 576 = 128 ∧
      (c + 128 * CGRowArithmetic.buyer w) % 576 = 210 ∧
      (c + 129 * CGRowArithmetic.buyer w) % 576 = 292 ∧
      (c + 130 * CGRowArithmetic.buyer w) % 576 = 374 ∧
      (c + 131 * CGRowArithmetic.buyer w) % 576 = 456 ∧
      (c + 132 * CGRowArithmetic.buyer w) % 576 = 538 ∧
      (c + 133 * CGRowArithmetic.buyer w) % 576 = 44 ∧
      (c + 134 * CGRowArithmetic.buyer w) % 576 = 126 ∧
      (c + 135 * CGRowArithmetic.buyer w) % 576 = 208 ∧
      (c + 136 * CGRowArithmetic.buyer w) % 576 = 290 ∧
      (c + 137 * CGRowArithmetic.buyer w) % 576 = 372 ∧
      (c + 138 * CGRowArithmetic.buyer w) % 576 = 454 ∧
      (c + 139 * CGRowArithmetic.buyer w) % 576 = 536 ∧
      (c + 140 * CGRowArithmetic.buyer w) % 576 = 42 ∧
      (c + 141 * CGRowArithmetic.buyer w) % 576 = 124 ∧
      (c + 142 * CGRowArithmetic.buyer w) % 576 = 206 ∧
      (c + 143 * CGRowArithmetic.buyer w) % 576 = 288 ∧
      (c + 144 * CGRowArithmetic.buyer w) % 576 = 370 ∧
      (c + 145 * CGRowArithmetic.buyer w) % 576 = 452 ∧
      (c + 146 * CGRowArithmetic.buyer w) % 576 = 534 ∧
      (c + 147 * CGRowArithmetic.buyer w) % 576 = 40 ∧
      (c + 148 * CGRowArithmetic.buyer w) % 576 = 122 ∧
      (c + 149 * CGRowArithmetic.buyer w) % 576 = 204 ∧
      (c + 150 * CGRowArithmetic.buyer w) % 576 = 286 ∧
      (c + 151 * CGRowArithmetic.buyer w) % 576 = 368 ∧
      (c + 152 * CGRowArithmetic.buyer w) % 576 = 450 ∧
      (c + 153 * CGRowArithmetic.buyer w) % 576 = 532 ∧
      (c + 154 * CGRowArithmetic.buyer w) % 576 = 38 ∧
      (c + 155 * CGRowArithmetic.buyer w) % 576 = 120 ∧
      (c + 156 * CGRowArithmetic.buyer w) % 576 = 202 ∧
      (c + 157 * CGRowArithmetic.buyer w) % 576 = 284 ∧
      (c + 158 * CGRowArithmetic.buyer w) % 576 = 366 ∧
      (c + 159 * CGRowArithmetic.buyer w) % 576 = 448 ∧
      (c + 160 * CGRowArithmetic.buyer w) % 576 = 530 ∧
      (c + 161 * CGRowArithmetic.buyer w) % 576 = 36 ∧
      (c + 162 * CGRowArithmetic.buyer w) % 576 = 118 ∧
      (c + 163 * CGRowArithmetic.buyer w) % 576 = 200 ∧
      (c + 164 * CGRowArithmetic.buyer w) % 576 = 282 ∧
      (c + 165 * CGRowArithmetic.buyer w) % 576 = 364 ∧
      (c + 166 * CGRowArithmetic.buyer w) % 576 = 446 ∧
      (c + 167 * CGRowArithmetic.buyer w) % 576 = 528 ∧
      (c + 168 * CGRowArithmetic.buyer w) % 576 = 34 ∧
      (c + 169 * CGRowArithmetic.buyer w) % 576 = 116 ∧
      (c + 170 * CGRowArithmetic.buyer w) % 576 = 198 ∧
      (c + 171 * CGRowArithmetic.buyer w) % 576 = 280 ∧
      (c + 172 * CGRowArithmetic.buyer w) % 576 = 362 ∧
      (c + 173 * CGRowArithmetic.buyer w) % 576 = 444 ∧
      (c + 174 * CGRowArithmetic.buyer w) % 576 = 526 ∧
      (c + 175 * CGRowArithmetic.buyer w) % 576 = 32 ∧
      (c + 176 * CGRowArithmetic.buyer w) % 576 = 114 ∧
      (c + 177 * CGRowArithmetic.buyer w) % 576 = 196 ∧
      (c + 178 * CGRowArithmetic.buyer w) % 576 = 278 ∧
      (c + 179 * CGRowArithmetic.buyer w) % 576 = 360 ∧
      (c + 180 * CGRowArithmetic.buyer w) % 576 = 442 ∧
      (c + 181 * CGRowArithmetic.buyer w) % 576 = 524 ∧
      (c + 182 * CGRowArithmetic.buyer w) % 576 = 30 ∧
      (c + 183 * CGRowArithmetic.buyer w) % 576 = 112 ∧
      (c + 184 * CGRowArithmetic.buyer w) % 576 = 194 ∧
      (c + 185 * CGRowArithmetic.buyer w) % 576 = 276 ∧
      (c + 186 * CGRowArithmetic.buyer w) % 576 = 358 ∧
      (c + 187 * CGRowArithmetic.buyer w) % 576 = 440 ∧
      (c + 188 * CGRowArithmetic.buyer w) % 576 = 522 ∧
      (c + 189 * CGRowArithmetic.buyer w) % 576 = 28 ∧
      (c + 190 * CGRowArithmetic.buyer w) % 576 = 110 ∧
      (c + 191 * CGRowArithmetic.buyer w) % 576 = 192 ∧
      (c + 192 * CGRowArithmetic.buyer w) % 576 = 274 ∧
      (c + 193 * CGRowArithmetic.buyer w) % 576 = 356 ∧
      (c + 194 * CGRowArithmetic.buyer w) % 576 = 438 ∧
      (c + 195 * CGRowArithmetic.buyer w) % 576 = 520 ∧
      (c + 196 * CGRowArithmetic.buyer w) % 576 = 26 ∧
      (c + 197 * CGRowArithmetic.buyer w) % 576 = 108 ∧
      (c + 198 * CGRowArithmetic.buyer w) % 576 = 190 ∧
      (c + 199 * CGRowArithmetic.buyer w) % 576 = 272 ∧
      (c + 200 * CGRowArithmetic.buyer w) % 576 = 354 ∧
      (c + 201 * CGRowArithmetic.buyer w) % 576 = 436 ∧
      (c + 202 * CGRowArithmetic.buyer w) % 576 = 518 ∧
      (c + 203 * CGRowArithmetic.buyer w) % 576 = 24 ∧
      (c + 204 * CGRowArithmetic.buyer w) % 576 = 106 ∧
      (c + 205 * CGRowArithmetic.buyer w) % 576 = 188 ∧
      (c + 206 * CGRowArithmetic.buyer w) % 576 = 270 ∧
      (c + 207 * CGRowArithmetic.buyer w) % 576 = 352 ∧
      (c + 208 * CGRowArithmetic.buyer w) % 576 = 434 ∧
      (c + 209 * CGRowArithmetic.buyer w) % 576 = 516 ∧
      (c + 210 * CGRowArithmetic.buyer w) % 576 = 22 ∧
      (c + 211 * CGRowArithmetic.buyer w) % 576 = 104 ∧
      (c + 212 * CGRowArithmetic.buyer w) % 576 = 186 ∧
      (c + 213 * CGRowArithmetic.buyer w) % 576 = 268 ∧
      (c + 214 * CGRowArithmetic.buyer w) % 576 = 350 ∧
      (c + 215 * CGRowArithmetic.buyer w) % 576 = 432 ∧
      (c + 216 * CGRowArithmetic.buyer w) % 576 = 514 ∧
      (c + 217 * CGRowArithmetic.buyer w) % 576 = 20 ∧
      (c + 218 * CGRowArithmetic.buyer w) % 576 = 102 ∧
      (c + 219 * CGRowArithmetic.buyer w) % 576 = 184 ∧
      (c + 220 * CGRowArithmetic.buyer w) % 576 = 266 ∧
      (c + 221 * CGRowArithmetic.buyer w) % 576 = 348 ∧
      (c + 222 * CGRowArithmetic.buyer w) % 576 = 430 ∧
      (c + 223 * CGRowArithmetic.buyer w) % 576 = 512 ∧
      (c + 224 * CGRowArithmetic.buyer w) % 576 = 18 ∧
      (c + 225 * CGRowArithmetic.buyer w) % 576 = 100 ∧
      (c + 226 * CGRowArithmetic.buyer w) % 576 = 182 ∧
      (c + 227 * CGRowArithmetic.buyer w) % 576 = 264 ∧
      (c + 228 * CGRowArithmetic.buyer w) % 576 = 346 ∧
      (c + 229 * CGRowArithmetic.buyer w) % 576 = 428 ∧
      (c + 230 * CGRowArithmetic.buyer w) % 576 = 510 ∧
      (c + 231 * CGRowArithmetic.buyer w) % 576 = 16 := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_signature_iff
        hit).1 h
    have hlin := sevenRow_c_add_two_hundred_thirty_one_buyer_mod_576 hit
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hlin⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202, h203, h204, h205, h206, h207, h208, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, h220, h221, h222, h223, h224, h225, h226, h227, h228, h229, h230, h231, h232, h233, h234, h235, h236, h237, h238, h239, h240, h241, h242, h243, h244, h245, h246, h247, h248, h249, h250, h251, h252, h253, h254, h255, h256, h257, h258, h259, h260, h261, h262, h263, h264, h265, h266, h267, h268, h269, h270, h271, h272, h273, h274, h275, h276, h277, h278, h279, h280, h281, h282, h283, h284, h285, h286, h287, h288, h289, h290, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202, h203, h204, h205, h206, h207, h208, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, h220, h221, h222, h223, h224, h225, h226, h227, h228, h229, h230, h231, h232, h233, h234, h235, h236, h237, h238, h239, h240, h241, h242, h243, h244, h245, h246, h247, h248, h249, h250, h251, h252, h253, h254, h255, h256, h257, h258, h259, h260, h261, h262, h263, h264, h265, h266, h267, h268, h269, h270, h271, h272, h273, h274, h275, h276, h277, h278, h279, h280, h281, h282, h283, h284, h285, h286, h287, h288, h289, h290⟩

/-- Collapsed with failure of row-owner Paid is
impossible. -/
theorem collapsed_not_ownerPaid_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧ ¬ RowOwnerPaid c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.collapsed_not_ownerPaid_cPlus230Buyer576Signature_impossible
    hit
theorem ownerPaid_unpaid_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.ownerPaid_unpaid_cPlus230Buyer576Signature_impossible
    hit
theorem not_ownerPaid_not_unpaid_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_ownerPaid_not_unpaid_cPlus230Buyer576Signature_impossible
    hit
theorem not_ownerPaid_not_cheaper_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_ownerPaid_not_cheaper_cPlus230Buyer576Signature_impossible
    hit
theorem not_ownerPaid_not_twoIff_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_ownerPaid_not_twoIff_cPlus230Buyer576Signature_impossible
    hit
theorem not_cheaper_not_quotient_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cheaper_not_quotient_cPlus230Buyer576Signature_impossible
    hit
theorem not_twoIff_quotient_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_twoIff_quotient_cPlus230Buyer576Signature_impossible
    hit
theorem ownerPaid_cheaper_twoIff_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.ownerPaid_cheaper_twoIff_cPlus230Buyer576Signature_impossible
    hit
theorem discounted_not_cheaper_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (Discounted c ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.discounted_not_cheaper_cPlus230Buyer576Signature_impossible
    hit
theorem not_discounted_cheaper_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ Discounted c ∧ weight c < weight (CGRowArithmetic.buyer w)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_discounted_cheaper_cPlus230Buyer576Signature_impossible
    hit
theorem singleIff_not_quotient_not_unpaid_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.singleIff_not_quotient_not_unpaid_cPlus230Buyer576Signature_impossible
    hit
theorem not_singleIff_quotient_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_singleIff_quotient_cPlus230Buyer576Signature_impossible
    hit
theorem not_singleIff_unpaid_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_singleIff_unpaid_cPlus230Buyer576Signature_impossible
    hit
theorem cheaperSingleIff_not_quotient_not_unpaid_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.cheaperSingleIff_not_quotient_not_unpaid_cPlus230Buyer576Signature_impossible
    hit
theorem not_cheaperSingleIff_quotient_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cheaperSingleIff_quotient_cPlus230Buyer576Signature_impossible
    hit
theorem not_cheaperSingleIff_unpaid_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cheaperSingleIff_unpaid_cPlus230Buyer576Signature_impossible
    hit
theorem alien_quotient_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((∃ h, AlienWitnessOwner h c w) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.alien_quotient_cPlus230Buyer576Signature_impossible
    hit
theorem not_alien_not_quotient_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (∃ h, AlienWitnessOwner h c w) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_alien_not_quotient_cPlus230Buyer576Signature_impossible
    hit
theorem witnessUnique_not_quotient_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (WitnessOwnerUnique c ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.witnessUnique_not_quotient_cPlus230Buyer576Signature_impossible
    hit
theorem not_witnessUnique_quotient_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ WitnessOwnerUnique c ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_witnessUnique_quotient_cPlus230Buyer576Signature_impossible
    hit
theorem pickUnique_not_witnessUnique_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (PickUnique c ∧ ¬ WitnessOwnerUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.pickUnique_not_witnessUnique_cPlus230Buyer576Signature_impossible
    hit
theorem not_pickUnique_witnessUnique_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ PickUnique c ∧ WitnessOwnerUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_pickUnique_witnessUnique_cPlus230Buyer576Signature_impossible
    hit
theorem witnessExists_not_discounted_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((∃ h, WitnessOwner h c) ∧ ¬ Discounted c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.witnessExists_not_discounted_cPlus230Buyer576Signature_impossible
    hit
theorem not_witnessExists_discounted_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (∃ h, WitnessOwner h c) ∧ Discounted c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_witnessExists_discounted_cPlus230Buyer576Signature_impossible
    hit
theorem not_ownOne_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ Row314OwnTwoLift.OwnOne c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_ownOne_cPlus230Buyer576Signature_impossible
    hit
theorem not_priceDiscountedIff_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
        Discounted c)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_priceDiscountedIff_cPlus230Buyer576Signature_impossible
    hit
theorem not_terminalMatch_cPlus231Buyer576Signature_impossible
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
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_terminalMatch_cPlus230Buyer576Signature_impossible
    hit
theorem not_cModNine_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 9 = 1) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cModNine_cPlus230Buyer576Signature_impossible
    hit
theorem not_wMod_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
          w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
          w % 6561 = 3427)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_wMod_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 576 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod576_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerWindow_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (CGRowArithmetic.buyer w < c ∧
        c < 2 ^ 30 * CGRowArithmetic.buyer w)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerWindow_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 576 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod64_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 64 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod64_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod64_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 64 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod64_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod32_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 32 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod32_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod32_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 32 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod32_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod16_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 16 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod16_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod16_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 16 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod16_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod8_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 8 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod8_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod8_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 8 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod8_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod4_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 4 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod4_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod4_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 4 = 2) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod4_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod2_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 2 = 0) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod2_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod2_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 2 = 0) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod2_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod3_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 3 = 1) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod3_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod3_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 3 = 1) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod3_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod6_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 6 = 4) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod6_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod6_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 6 = 4) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod6_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod12_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 12 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod12_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod12_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 12 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod12_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod24_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 24 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod24_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod24_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 24 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod24_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod48_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 48 = 34) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod48_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod48_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 48 = 34) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod48_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod96_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 96 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod96_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod96_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 96 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod96_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod192_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 192 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod192_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod192_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 192 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod192_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod288_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 288 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod288_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod288_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 288 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod288_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod144_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 144 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod144_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod144_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 144 = 82) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod144_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod72_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 72 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod72_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod72_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 72 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod72_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod36_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 36 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod36_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod36_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 36 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod36_cPlus230Buyer576Signature_impossible
    hit
theorem not_cMod18_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ c % 18 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cMod18_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod18_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 18 = 10) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod18_cPlus230Buyer576Signature_impossible
    hit
theorem not_buyerMod9_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ CGRowArithmetic.buyer w % 9 = 1) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_buyerMod9_cPlus230Buyer576Signature_impossible
    hit
theorem not_diff576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c - CGRowArithmetic.buyer w) % 576 = 0) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_diff576_cPlus230Buyer576Signature_impossible
    hit
theorem not_sum576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + CGRowArithmetic.buyer w) % 576 = 164) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_sum576_cPlus230Buyer576Signature_impossible
    hit
theorem not_prod576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c * CGRowArithmetic.buyer w) % 576 = 388) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_prod576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus2Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 2 * CGRowArithmetic.buyer w) % 576 = 246) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus2Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus3Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 3 * CGRowArithmetic.buyer w) % 576 = 328) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus3Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus4Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 4 * CGRowArithmetic.buyer w) % 576 = 410) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus4Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus5Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 5 * CGRowArithmetic.buyer w) % 576 = 492) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus5Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus6Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 6 * CGRowArithmetic.buyer w) % 576 = 574) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus6Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus7Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 7 * CGRowArithmetic.buyer w) % 576 = 80) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus7Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus8Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 8 * CGRowArithmetic.buyer w) % 576 = 162) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus8Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus9Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 9 * CGRowArithmetic.buyer w) % 576 = 244) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus9Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus10Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 10 * CGRowArithmetic.buyer w) % 576 = 326) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus10Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus11Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 11 * CGRowArithmetic.buyer w) % 576 = 408) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus11Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus12Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 12 * CGRowArithmetic.buyer w) % 576 = 490) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus12Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus13Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 13 * CGRowArithmetic.buyer w) % 576 = 572) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus13Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus14Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 14 * CGRowArithmetic.buyer w) % 576 = 78) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus14Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus15Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 15 * CGRowArithmetic.buyer w) % 576 = 160) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus15Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus16Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 16 * CGRowArithmetic.buyer w) % 576 = 242) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus16Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus17Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 17 * CGRowArithmetic.buyer w) % 576 = 324) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus17Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus18Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 18 * CGRowArithmetic.buyer w) % 576 = 406) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus18Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus19Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 19 * CGRowArithmetic.buyer w) % 576 = 488) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus19Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus20Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 20 * CGRowArithmetic.buyer w) % 576 = 570) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus20Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus21Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 21 * CGRowArithmetic.buyer w) % 576 = 76) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus21Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus22Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 22 * CGRowArithmetic.buyer w) % 576 = 158) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus22Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus23Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 23 * CGRowArithmetic.buyer w) % 576 = 240) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus23Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus24Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 24 * CGRowArithmetic.buyer w) % 576 = 322) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus24Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus25Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 25 * CGRowArithmetic.buyer w) % 576 = 404) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus25Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus26Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 26 * CGRowArithmetic.buyer w) % 576 = 486) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus26Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus27Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 27 * CGRowArithmetic.buyer w) % 576 = 568) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus27Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus28Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 28 * CGRowArithmetic.buyer w) % 576 = 74) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus28Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus29Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 29 * CGRowArithmetic.buyer w) % 576 = 156) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus29Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus30Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 30 * CGRowArithmetic.buyer w) % 576 = 238) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus30Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus31Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 31 * CGRowArithmetic.buyer w) % 576 = 320) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus31Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus32Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 32 * CGRowArithmetic.buyer w) % 576 = 402) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus32Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus33Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 33 * CGRowArithmetic.buyer w) % 576 = 484) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus33Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus34Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 34 * CGRowArithmetic.buyer w) % 576 = 566) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus34Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus35Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 35 * CGRowArithmetic.buyer w) % 576 = 72) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus35Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus36Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 36 * CGRowArithmetic.buyer w) % 576 = 154) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus36Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus37Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 37 * CGRowArithmetic.buyer w) % 576 = 236) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus37Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus38Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 38 * CGRowArithmetic.buyer w) % 576 = 318) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus38Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus39Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 39 * CGRowArithmetic.buyer w) % 576 = 400) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus39Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus40Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 40 * CGRowArithmetic.buyer w) % 576 = 482) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus40Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus41Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 41 * CGRowArithmetic.buyer w) % 576 = 564) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus41Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus42Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 42 * CGRowArithmetic.buyer w) % 576 = 70) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus42Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus43Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 43 * CGRowArithmetic.buyer w) % 576 = 152) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus43Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus44Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 44 * CGRowArithmetic.buyer w) % 576 = 234) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus44Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus45Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 45 * CGRowArithmetic.buyer w) % 576 = 316) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus45Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus46Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 46 * CGRowArithmetic.buyer w) % 576 = 398) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus46Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus47Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 47 * CGRowArithmetic.buyer w) % 576 = 480) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus47Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus48Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 48 * CGRowArithmetic.buyer w) % 576 = 562) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus48Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus49Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 49 * CGRowArithmetic.buyer w) % 576 = 68) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus49Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus50Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 50 * CGRowArithmetic.buyer w) % 576 = 150) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus50Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus51Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 51 * CGRowArithmetic.buyer w) % 576 = 232) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus51Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus52Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 52 * CGRowArithmetic.buyer w) % 576 = 314) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus52Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus53Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 53 * CGRowArithmetic.buyer w) % 576 = 396) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus53Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus54Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 54 * CGRowArithmetic.buyer w) % 576 = 478) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus54Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus55Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 55 * CGRowArithmetic.buyer w) % 576 = 560) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus55Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus56Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 56 * CGRowArithmetic.buyer w) % 576 = 66) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus56Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus57Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 57 * CGRowArithmetic.buyer w) % 576 = 148) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus57Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus58Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 58 * CGRowArithmetic.buyer w) % 576 = 230) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus58Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus59Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 59 * CGRowArithmetic.buyer w) % 576 = 312) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus59Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus60Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 60 * CGRowArithmetic.buyer w) % 576 = 394) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus60Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus61Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 61 * CGRowArithmetic.buyer w) % 576 = 476) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus61Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus62Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 62 * CGRowArithmetic.buyer w) % 576 = 558) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus62Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus63Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 63 * CGRowArithmetic.buyer w) % 576 = 64) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus63Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus64Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 64 * CGRowArithmetic.buyer w) % 576 = 146) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus64Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus65Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 65 * CGRowArithmetic.buyer w) % 576 = 228) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus65Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus66Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 66 * CGRowArithmetic.buyer w) % 576 = 310) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus66Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus67Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 67 * CGRowArithmetic.buyer w) % 576 = 392) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus67Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus68Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 68 * CGRowArithmetic.buyer w) % 576 = 474) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus68Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus69Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 69 * CGRowArithmetic.buyer w) % 576 = 556) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus69Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus70Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 70 * CGRowArithmetic.buyer w) % 576 = 62) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus70Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus71Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 71 * CGRowArithmetic.buyer w) % 576 = 144) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus71Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus72Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 72 * CGRowArithmetic.buyer w) % 576 = 226) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus72Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus73Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 73 * CGRowArithmetic.buyer w) % 576 = 308) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus73Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus74Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 74 * CGRowArithmetic.buyer w) % 576 = 390) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus74Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus75Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 75 * CGRowArithmetic.buyer w) % 576 = 472) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus75Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus76Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 76 * CGRowArithmetic.buyer w) % 576 = 554) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus76Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus77Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 77 * CGRowArithmetic.buyer w) % 576 = 60) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus77Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus78Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 78 * CGRowArithmetic.buyer w) % 576 = 142) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus78Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus79Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 79 * CGRowArithmetic.buyer w) % 576 = 224) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus79Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus80Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 80 * CGRowArithmetic.buyer w) % 576 = 306) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus80Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus81Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 81 * CGRowArithmetic.buyer w) % 576 = 388) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus81Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus82Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 82 * CGRowArithmetic.buyer w) % 576 = 470) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus82Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus83Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 83 * CGRowArithmetic.buyer w) % 576 = 552) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus83Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus84Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 84 * CGRowArithmetic.buyer w) % 576 = 58) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus84Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus85Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 85 * CGRowArithmetic.buyer w) % 576 = 140) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus85Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus86Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 86 * CGRowArithmetic.buyer w) % 576 = 222) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus86Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus87Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 87 * CGRowArithmetic.buyer w) % 576 = 304) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus87Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus88Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 88 * CGRowArithmetic.buyer w) % 576 = 386) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus88Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus89Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 89 * CGRowArithmetic.buyer w) % 576 = 468) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus89Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus90Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 90 * CGRowArithmetic.buyer w) % 576 = 550) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus90Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus91Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 91 * CGRowArithmetic.buyer w) % 576 = 56) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus91Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus92Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 92 * CGRowArithmetic.buyer w) % 576 = 138) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus92Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus93Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 93 * CGRowArithmetic.buyer w) % 576 = 220) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus93Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus94Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 94 * CGRowArithmetic.buyer w) % 576 = 302) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus94Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus95Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 95 * CGRowArithmetic.buyer w) % 576 = 384) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus95Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus96Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 96 * CGRowArithmetic.buyer w) % 576 = 466) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus96Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus97Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 97 * CGRowArithmetic.buyer w) % 576 = 548) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus97Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus98Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 98 * CGRowArithmetic.buyer w) % 576 = 54) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus98Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus99Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 99 * CGRowArithmetic.buyer w) % 576 = 136) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus99Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus100Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 100 * CGRowArithmetic.buyer w) % 576 = 218) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus100Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus101Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 101 * CGRowArithmetic.buyer w) % 576 = 300) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus101Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus102Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 102 * CGRowArithmetic.buyer w) % 576 = 382) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus102Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus103Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 103 * CGRowArithmetic.buyer w) % 576 = 464) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus103Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus104Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 104 * CGRowArithmetic.buyer w) % 576 = 546) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus104Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus105Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 105 * CGRowArithmetic.buyer w) % 576 = 52) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus105Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus106Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 106 * CGRowArithmetic.buyer w) % 576 = 134) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus106Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus107Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 107 * CGRowArithmetic.buyer w) % 576 = 216) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus107Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus108Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 108 * CGRowArithmetic.buyer w) % 576 = 298) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus108Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus109Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 109 * CGRowArithmetic.buyer w) % 576 = 380) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus109Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus110Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 110 * CGRowArithmetic.buyer w) % 576 = 462) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus110Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus111Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 111 * CGRowArithmetic.buyer w) % 576 = 544) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus111Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus112Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 112 * CGRowArithmetic.buyer w) % 576 = 50) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus112Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus113Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 113 * CGRowArithmetic.buyer w) % 576 = 132) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus113Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus114Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 114 * CGRowArithmetic.buyer w) % 576 = 214) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus114Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus115Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 115 * CGRowArithmetic.buyer w) % 576 = 296) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus115Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus116Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 116 * CGRowArithmetic.buyer w) % 576 = 378) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus116Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus117Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 117 * CGRowArithmetic.buyer w) % 576 = 460) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus117Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus118Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 118 * CGRowArithmetic.buyer w) % 576 = 542) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus118Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus119Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 119 * CGRowArithmetic.buyer w) % 576 = 48) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus119Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus120Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 120 * CGRowArithmetic.buyer w) % 576 = 130) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus120Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus121Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 121 * CGRowArithmetic.buyer w) % 576 = 212) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus121Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus122Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 122 * CGRowArithmetic.buyer w) % 576 = 294) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus122Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus123Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 123 * CGRowArithmetic.buyer w) % 576 = 376) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus123Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus124Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 124 * CGRowArithmetic.buyer w) % 576 = 458) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus124Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus125Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 125 * CGRowArithmetic.buyer w) % 576 = 540) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus125Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus126Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 126 * CGRowArithmetic.buyer w) % 576 = 46) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus126Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus127Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 127 * CGRowArithmetic.buyer w) % 576 = 128) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus127Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus128Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 128 * CGRowArithmetic.buyer w) % 576 = 210) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus128Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus129Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 129 * CGRowArithmetic.buyer w) % 576 = 292) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus129Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus130Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 130 * CGRowArithmetic.buyer w) % 576 = 374) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus130Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus131Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 131 * CGRowArithmetic.buyer w) % 576 = 456) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus131Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus132Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 132 * CGRowArithmetic.buyer w) % 576 = 538) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus132Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus133Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 133 * CGRowArithmetic.buyer w) % 576 = 44) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus133Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus134Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 134 * CGRowArithmetic.buyer w) % 576 = 126) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus134Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus135Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 135 * CGRowArithmetic.buyer w) % 576 = 208) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus135Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus136Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 136 * CGRowArithmetic.buyer w) % 576 = 290) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus136Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus137Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 137 * CGRowArithmetic.buyer w) % 576 = 372) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus137Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus138Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 138 * CGRowArithmetic.buyer w) % 576 = 454) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus138Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus139Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 139 * CGRowArithmetic.buyer w) % 576 = 536) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus139Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus140Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 140 * CGRowArithmetic.buyer w) % 576 = 42) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus140Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus141Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 141 * CGRowArithmetic.buyer w) % 576 = 124) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus141Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus142Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 142 * CGRowArithmetic.buyer w) % 576 = 206) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus142Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus143Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 143 * CGRowArithmetic.buyer w) % 576 = 288) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus143Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus144Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 144 * CGRowArithmetic.buyer w) % 576 = 370) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus144Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus145Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 145 * CGRowArithmetic.buyer w) % 576 = 452) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus145Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus146Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 146 * CGRowArithmetic.buyer w) % 576 = 534) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus146Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus147Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 147 * CGRowArithmetic.buyer w) % 576 = 40) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus147Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus148Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 148 * CGRowArithmetic.buyer w) % 576 = 122) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus148Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus149Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 149 * CGRowArithmetic.buyer w) % 576 = 204) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus149Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus150Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 150 * CGRowArithmetic.buyer w) % 576 = 286) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus150Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus151Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 151 * CGRowArithmetic.buyer w) % 576 = 368) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus151Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus152Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 152 * CGRowArithmetic.buyer w) % 576 = 450) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus152Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus153Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 153 * CGRowArithmetic.buyer w) % 576 = 532) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus153Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus154Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 154 * CGRowArithmetic.buyer w) % 576 = 38) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus154Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus155Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 155 * CGRowArithmetic.buyer w) % 576 = 120) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus155Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus156Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 156 * CGRowArithmetic.buyer w) % 576 = 202) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus156Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus157Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 157 * CGRowArithmetic.buyer w) % 576 = 284) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus157Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus158Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 158 * CGRowArithmetic.buyer w) % 576 = 366) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus158Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus159Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 159 * CGRowArithmetic.buyer w) % 576 = 448) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus159Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus160Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 160 * CGRowArithmetic.buyer w) % 576 = 530) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus160Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus161Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 161 * CGRowArithmetic.buyer w) % 576 = 36) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus161Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus162Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 162 * CGRowArithmetic.buyer w) % 576 = 118) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus162Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus163Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 163 * CGRowArithmetic.buyer w) % 576 = 200) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus163Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus164Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 164 * CGRowArithmetic.buyer w) % 576 = 282) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus164Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus165Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 165 * CGRowArithmetic.buyer w) % 576 = 364) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus165Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus166Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 166 * CGRowArithmetic.buyer w) % 576 = 446) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus166Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus167Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 167 * CGRowArithmetic.buyer w) % 576 = 528) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus167Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus168Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 168 * CGRowArithmetic.buyer w) % 576 = 34) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus168Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus169Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 169 * CGRowArithmetic.buyer w) % 576 = 116) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus169Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus170Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 170 * CGRowArithmetic.buyer w) % 576 = 198) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus170Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus171Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 171 * CGRowArithmetic.buyer w) % 576 = 280) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus171Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus172Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 172 * CGRowArithmetic.buyer w) % 576 = 362) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus172Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus173Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 173 * CGRowArithmetic.buyer w) % 576 = 444) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus173Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus174Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 174 * CGRowArithmetic.buyer w) % 576 = 526) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus174Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus175Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 175 * CGRowArithmetic.buyer w) % 576 = 32) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus175Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus176Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 176 * CGRowArithmetic.buyer w) % 576 = 114) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus176Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus177Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 177 * CGRowArithmetic.buyer w) % 576 = 196) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus177Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus178Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 178 * CGRowArithmetic.buyer w) % 576 = 278) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus178Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus179Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 179 * CGRowArithmetic.buyer w) % 576 = 360) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus179Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus180Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 180 * CGRowArithmetic.buyer w) % 576 = 442) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus180Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus181Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 181 * CGRowArithmetic.buyer w) % 576 = 524) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus181Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus182Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 182 * CGRowArithmetic.buyer w) % 576 = 30) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus182Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus183Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 183 * CGRowArithmetic.buyer w) % 576 = 112) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus183Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus184Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 184 * CGRowArithmetic.buyer w) % 576 = 194) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus184Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus185Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 185 * CGRowArithmetic.buyer w) % 576 = 276) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus185Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus186Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 186 * CGRowArithmetic.buyer w) % 576 = 358) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus186Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus187Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 187 * CGRowArithmetic.buyer w) % 576 = 440) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus187Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus188Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 188 * CGRowArithmetic.buyer w) % 576 = 522) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus188Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus189Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 189 * CGRowArithmetic.buyer w) % 576 = 28) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus189Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus190Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 190 * CGRowArithmetic.buyer w) % 576 = 110) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus190Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus191Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 191 * CGRowArithmetic.buyer w) % 576 = 192) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus191Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus192Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 192 * CGRowArithmetic.buyer w) % 576 = 274) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus192Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus193Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 193 * CGRowArithmetic.buyer w) % 576 = 356) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus193Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus194Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 194 * CGRowArithmetic.buyer w) % 576 = 438) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus194Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus195Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 195 * CGRowArithmetic.buyer w) % 576 = 520) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus195Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus196Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 196 * CGRowArithmetic.buyer w) % 576 = 26) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus196Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus197Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 197 * CGRowArithmetic.buyer w) % 576 = 108) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus197Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus198Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 198 * CGRowArithmetic.buyer w) % 576 = 190) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus198Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus199Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 199 * CGRowArithmetic.buyer w) % 576 = 272) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus199Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus200Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 200 * CGRowArithmetic.buyer w) % 576 = 354) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus200Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus201Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 201 * CGRowArithmetic.buyer w) % 576 = 436) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus201Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus202Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 202 * CGRowArithmetic.buyer w) % 576 = 518) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus202Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus203Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 203 * CGRowArithmetic.buyer w) % 576 = 24) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus203Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus204Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 204 * CGRowArithmetic.buyer w) % 576 = 106) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus204Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus205Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 205 * CGRowArithmetic.buyer w) % 576 = 188) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus205Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus206Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 206 * CGRowArithmetic.buyer w) % 576 = 270) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus206Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus207Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 207 * CGRowArithmetic.buyer w) % 576 = 352) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus207Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus208Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 208 * CGRowArithmetic.buyer w) % 576 = 434) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus208Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus209Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 209 * CGRowArithmetic.buyer w) % 576 = 516) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus209Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus210Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 210 * CGRowArithmetic.buyer w) % 576 = 22) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus210Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus211Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 211 * CGRowArithmetic.buyer w) % 576 = 104) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus211Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus212Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 212 * CGRowArithmetic.buyer w) % 576 = 186) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus212Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus213Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 213 * CGRowArithmetic.buyer w) % 576 = 268) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus213Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus214Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 214 * CGRowArithmetic.buyer w) % 576 = 350) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus214Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus215Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 215 * CGRowArithmetic.buyer w) % 576 = 432) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus215Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus216Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 216 * CGRowArithmetic.buyer w) % 576 = 514) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus216Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus217Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 217 * CGRowArithmetic.buyer w) % 576 = 20) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus217Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus218Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 218 * CGRowArithmetic.buyer w) % 576 = 102) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus218Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus219Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 219 * CGRowArithmetic.buyer w) % 576 = 184) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus219Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus220Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 220 * CGRowArithmetic.buyer w) % 576 = 266) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus220Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus221Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 221 * CGRowArithmetic.buyer w) % 576 = 348) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus221Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus222Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 222 * CGRowArithmetic.buyer w) % 576 = 430) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus222Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus223Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 223 * CGRowArithmetic.buyer w) % 576 = 512) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus223Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus224Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 224 * CGRowArithmetic.buyer w) % 576 = 18) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus224Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus225Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 225 * CGRowArithmetic.buyer w) % 576 = 100) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus225Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus226Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 226 * CGRowArithmetic.buyer w) % 576 = 182) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus226Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus227Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 227 * CGRowArithmetic.buyer w) % 576 = 264) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus227Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus228Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 228 * CGRowArithmetic.buyer w) % 576 = 346) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus228Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus229Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 229 * CGRowArithmetic.buyer w) % 576 = 428) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus229Buyer576_cPlus230Buyer576Signature_impossible
    hit
theorem not_cPlus230Buyer576_cPlus231Buyer576Signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 230 * CGRowArithmetic.buyer w) % 576 = 510) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus230B576SigRecovery.not_cPlus230Buyer576_impossible
    hit

set_option maxRecDepth 10000 in
/-- Failure of (c + 231 * buyer w) % 576 = 16 is impossible. -/
theorem not_cPlus231Buyer576_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (c + 231 * CGRowArithmetic.buyer w) % 576 = 16) := by
  intro hnot
  exact hnot
    (sevenRow_c_add_two_hundred_thirty_one_buyer_mod_576 hit)

set_option maxRecDepth 10000 in
/-- Six signatures cover every helper. -/
theorem ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_cPlus231Buyer576_signature_cover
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
        (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 ∧
        (c + 84 * CGRowArithmetic.buyer w) % 576 = 58 ∧
        (c + 85 * CGRowArithmetic.buyer w) % 576 = 140 ∧
        (c + 86 * CGRowArithmetic.buyer w) % 576 = 222 ∧
        (c + 87 * CGRowArithmetic.buyer w) % 576 = 304 ∧
        (c + 88 * CGRowArithmetic.buyer w) % 576 = 386 ∧
        (c + 89 * CGRowArithmetic.buyer w) % 576 = 468 ∧
        (c + 90 * CGRowArithmetic.buyer w) % 576 = 550 ∧
        (c + 91 * CGRowArithmetic.buyer w) % 576 = 56 ∧
        (c + 92 * CGRowArithmetic.buyer w) % 576 = 138 ∧
        (c + 93 * CGRowArithmetic.buyer w) % 576 = 220 ∧
        (c + 94 * CGRowArithmetic.buyer w) % 576 = 302 ∧
        (c + 95 * CGRowArithmetic.buyer w) % 576 = 384 ∧
        (c + 96 * CGRowArithmetic.buyer w) % 576 = 466 ∧
        (c + 97 * CGRowArithmetic.buyer w) % 576 = 548 ∧
        (c + 98 * CGRowArithmetic.buyer w) % 576 = 54 ∧
        (c + 99 * CGRowArithmetic.buyer w) % 576 = 136 ∧
        (c + 100 * CGRowArithmetic.buyer w) % 576 = 218 ∧
        (c + 101 * CGRowArithmetic.buyer w) % 576 = 300 ∧
        (c + 102 * CGRowArithmetic.buyer w) % 576 = 382 ∧
        (c + 103 * CGRowArithmetic.buyer w) % 576 = 464 ∧
        (c + 104 * CGRowArithmetic.buyer w) % 576 = 546 ∧
        (c + 105 * CGRowArithmetic.buyer w) % 576 = 52 ∧
        (c + 106 * CGRowArithmetic.buyer w) % 576 = 134 ∧
        (c + 107 * CGRowArithmetic.buyer w) % 576 = 216 ∧
        (c + 108 * CGRowArithmetic.buyer w) % 576 = 298 ∧
        (c + 109 * CGRowArithmetic.buyer w) % 576 = 380 ∧
        (c + 110 * CGRowArithmetic.buyer w) % 576 = 462 ∧
        (c + 111 * CGRowArithmetic.buyer w) % 576 = 544 ∧
        (c + 112 * CGRowArithmetic.buyer w) % 576 = 50 ∧
        (c + 113 * CGRowArithmetic.buyer w) % 576 = 132 ∧
        (c + 114 * CGRowArithmetic.buyer w) % 576 = 214 ∧
        (c + 115 * CGRowArithmetic.buyer w) % 576 = 296 ∧
        (c + 116 * CGRowArithmetic.buyer w) % 576 = 378 ∧
        (c + 117 * CGRowArithmetic.buyer w) % 576 = 460 ∧
        (c + 118 * CGRowArithmetic.buyer w) % 576 = 542 ∧
        (c + 119 * CGRowArithmetic.buyer w) % 576 = 48 ∧
        (c + 120 * CGRowArithmetic.buyer w) % 576 = 130 ∧
        (c + 121 * CGRowArithmetic.buyer w) % 576 = 212 ∧
        (c + 122 * CGRowArithmetic.buyer w) % 576 = 294 ∧
        (c + 123 * CGRowArithmetic.buyer w) % 576 = 376 ∧
        (c + 124 * CGRowArithmetic.buyer w) % 576 = 458 ∧
        (c + 125 * CGRowArithmetic.buyer w) % 576 = 540 ∧
        (c + 126 * CGRowArithmetic.buyer w) % 576 = 46 ∧
        (c + 127 * CGRowArithmetic.buyer w) % 576 = 128 ∧
        (c + 128 * CGRowArithmetic.buyer w) % 576 = 210 ∧
        (c + 129 * CGRowArithmetic.buyer w) % 576 = 292 ∧
        (c + 130 * CGRowArithmetic.buyer w) % 576 = 374 ∧
        (c + 131 * CGRowArithmetic.buyer w) % 576 = 456 ∧
        (c + 132 * CGRowArithmetic.buyer w) % 576 = 538 ∧
        (c + 133 * CGRowArithmetic.buyer w) % 576 = 44 ∧
        (c + 134 * CGRowArithmetic.buyer w) % 576 = 126 ∧
        (c + 135 * CGRowArithmetic.buyer w) % 576 = 208 ∧
        (c + 136 * CGRowArithmetic.buyer w) % 576 = 290 ∧
        (c + 137 * CGRowArithmetic.buyer w) % 576 = 372 ∧
        (c + 138 * CGRowArithmetic.buyer w) % 576 = 454 ∧
        (c + 139 * CGRowArithmetic.buyer w) % 576 = 536 ∧
        (c + 140 * CGRowArithmetic.buyer w) % 576 = 42 ∧
        (c + 141 * CGRowArithmetic.buyer w) % 576 = 124 ∧
        (c + 142 * CGRowArithmetic.buyer w) % 576 = 206 ∧
        (c + 143 * CGRowArithmetic.buyer w) % 576 = 288 ∧
        (c + 144 * CGRowArithmetic.buyer w) % 576 = 370 ∧
        (c + 145 * CGRowArithmetic.buyer w) % 576 = 452 ∧
        (c + 146 * CGRowArithmetic.buyer w) % 576 = 534 ∧
        (c + 147 * CGRowArithmetic.buyer w) % 576 = 40 ∧
        (c + 148 * CGRowArithmetic.buyer w) % 576 = 122 ∧
        (c + 149 * CGRowArithmetic.buyer w) % 576 = 204 ∧
        (c + 150 * CGRowArithmetic.buyer w) % 576 = 286 ∧
        (c + 151 * CGRowArithmetic.buyer w) % 576 = 368 ∧
        (c + 152 * CGRowArithmetic.buyer w) % 576 = 450 ∧
        (c + 153 * CGRowArithmetic.buyer w) % 576 = 532 ∧
        (c + 154 * CGRowArithmetic.buyer w) % 576 = 38 ∧
        (c + 155 * CGRowArithmetic.buyer w) % 576 = 120 ∧
        (c + 156 * CGRowArithmetic.buyer w) % 576 = 202 ∧
        (c + 157 * CGRowArithmetic.buyer w) % 576 = 284 ∧
        (c + 158 * CGRowArithmetic.buyer w) % 576 = 366 ∧
        (c + 159 * CGRowArithmetic.buyer w) % 576 = 448 ∧
        (c + 160 * CGRowArithmetic.buyer w) % 576 = 530 ∧
        (c + 161 * CGRowArithmetic.buyer w) % 576 = 36 ∧
        (c + 162 * CGRowArithmetic.buyer w) % 576 = 118 ∧
        (c + 163 * CGRowArithmetic.buyer w) % 576 = 200 ∧
        (c + 164 * CGRowArithmetic.buyer w) % 576 = 282 ∧
        (c + 165 * CGRowArithmetic.buyer w) % 576 = 364 ∧
        (c + 166 * CGRowArithmetic.buyer w) % 576 = 446 ∧
        (c + 167 * CGRowArithmetic.buyer w) % 576 = 528 ∧
        (c + 168 * CGRowArithmetic.buyer w) % 576 = 34 ∧
        (c + 169 * CGRowArithmetic.buyer w) % 576 = 116 ∧
        (c + 170 * CGRowArithmetic.buyer w) % 576 = 198 ∧
        (c + 171 * CGRowArithmetic.buyer w) % 576 = 280 ∧
        (c + 172 * CGRowArithmetic.buyer w) % 576 = 362 ∧
        (c + 173 * CGRowArithmetic.buyer w) % 576 = 444 ∧
        (c + 174 * CGRowArithmetic.buyer w) % 576 = 526 ∧
        (c + 175 * CGRowArithmetic.buyer w) % 576 = 32 ∧
        (c + 176 * CGRowArithmetic.buyer w) % 576 = 114 ∧
        (c + 177 * CGRowArithmetic.buyer w) % 576 = 196 ∧
        (c + 178 * CGRowArithmetic.buyer w) % 576 = 278 ∧
        (c + 179 * CGRowArithmetic.buyer w) % 576 = 360 ∧
        (c + 180 * CGRowArithmetic.buyer w) % 576 = 442 ∧
        (c + 181 * CGRowArithmetic.buyer w) % 576 = 524 ∧
        (c + 182 * CGRowArithmetic.buyer w) % 576 = 30 ∧
        (c + 183 * CGRowArithmetic.buyer w) % 576 = 112 ∧
        (c + 184 * CGRowArithmetic.buyer w) % 576 = 194 ∧
        (c + 185 * CGRowArithmetic.buyer w) % 576 = 276 ∧
        (c + 186 * CGRowArithmetic.buyer w) % 576 = 358 ∧
        (c + 187 * CGRowArithmetic.buyer w) % 576 = 440 ∧
        (c + 188 * CGRowArithmetic.buyer w) % 576 = 522 ∧
        (c + 189 * CGRowArithmetic.buyer w) % 576 = 28 ∧
        (c + 190 * CGRowArithmetic.buyer w) % 576 = 110 ∧
        (c + 191 * CGRowArithmetic.buyer w) % 576 = 192 ∧
        (c + 192 * CGRowArithmetic.buyer w) % 576 = 274 ∧
        (c + 193 * CGRowArithmetic.buyer w) % 576 = 356 ∧
        (c + 194 * CGRowArithmetic.buyer w) % 576 = 438 ∧
        (c + 195 * CGRowArithmetic.buyer w) % 576 = 520 ∧
        (c + 196 * CGRowArithmetic.buyer w) % 576 = 26 ∧
        (c + 197 * CGRowArithmetic.buyer w) % 576 = 108 ∧
        (c + 198 * CGRowArithmetic.buyer w) % 576 = 190 ∧
        (c + 199 * CGRowArithmetic.buyer w) % 576 = 272 ∧
        (c + 200 * CGRowArithmetic.buyer w) % 576 = 354 ∧
        (c + 201 * CGRowArithmetic.buyer w) % 576 = 436 ∧
        (c + 202 * CGRowArithmetic.buyer w) % 576 = 518 ∧
        (c + 203 * CGRowArithmetic.buyer w) % 576 = 24 ∧
        (c + 204 * CGRowArithmetic.buyer w) % 576 = 106 ∧
        (c + 205 * CGRowArithmetic.buyer w) % 576 = 188 ∧
        (c + 206 * CGRowArithmetic.buyer w) % 576 = 270 ∧
        (c + 207 * CGRowArithmetic.buyer w) % 576 = 352 ∧
        (c + 208 * CGRowArithmetic.buyer w) % 576 = 434 ∧
        (c + 209 * CGRowArithmetic.buyer w) % 576 = 516 ∧
        (c + 210 * CGRowArithmetic.buyer w) % 576 = 22 ∧
        (c + 211 * CGRowArithmetic.buyer w) % 576 = 104 ∧
        (c + 212 * CGRowArithmetic.buyer w) % 576 = 186 ∧
        (c + 213 * CGRowArithmetic.buyer w) % 576 = 268 ∧
        (c + 214 * CGRowArithmetic.buyer w) % 576 = 350 ∧
        (c + 215 * CGRowArithmetic.buyer w) % 576 = 432 ∧
        (c + 216 * CGRowArithmetic.buyer w) % 576 = 514 ∧
        (c + 217 * CGRowArithmetic.buyer w) % 576 = 20 ∧
        (c + 218 * CGRowArithmetic.buyer w) % 576 = 102 ∧
        (c + 219 * CGRowArithmetic.buyer w) % 576 = 184 ∧
        (c + 220 * CGRowArithmetic.buyer w) % 576 = 266 ∧
        (c + 221 * CGRowArithmetic.buyer w) % 576 = 348 ∧
        (c + 222 * CGRowArithmetic.buyer w) % 576 = 430 ∧
        (c + 223 * CGRowArithmetic.buyer w) % 576 = 512 ∧
        (c + 224 * CGRowArithmetic.buyer w) % 576 = 18 ∧
        (c + 225 * CGRowArithmetic.buyer w) % 576 = 100 ∧
        (c + 226 * CGRowArithmetic.buyer w) % 576 = 182 ∧
        (c + 227 * CGRowArithmetic.buyer w) % 576 = 264 ∧
        (c + 228 * CGRowArithmetic.buyer w) % 576 = 346 ∧
        (c + 229 * CGRowArithmetic.buyer w) % 576 = 428 ∧
        (c + 230 * CGRowArithmetic.buyer w) % 576 = 510 ∧
        (c + 231 * CGRowArithmetic.buyer w) % 576 = 16) ∨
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
        (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 ∧
        (c + 84 * CGRowArithmetic.buyer w) % 576 = 58 ∧
        (c + 85 * CGRowArithmetic.buyer w) % 576 = 140 ∧
        (c + 86 * CGRowArithmetic.buyer w) % 576 = 222 ∧
        (c + 87 * CGRowArithmetic.buyer w) % 576 = 304 ∧
        (c + 88 * CGRowArithmetic.buyer w) % 576 = 386 ∧
        (c + 89 * CGRowArithmetic.buyer w) % 576 = 468 ∧
        (c + 90 * CGRowArithmetic.buyer w) % 576 = 550 ∧
        (c + 91 * CGRowArithmetic.buyer w) % 576 = 56 ∧
        (c + 92 * CGRowArithmetic.buyer w) % 576 = 138 ∧
        (c + 93 * CGRowArithmetic.buyer w) % 576 = 220 ∧
        (c + 94 * CGRowArithmetic.buyer w) % 576 = 302 ∧
        (c + 95 * CGRowArithmetic.buyer w) % 576 = 384 ∧
        (c + 96 * CGRowArithmetic.buyer w) % 576 = 466 ∧
        (c + 97 * CGRowArithmetic.buyer w) % 576 = 548 ∧
        (c + 98 * CGRowArithmetic.buyer w) % 576 = 54 ∧
        (c + 99 * CGRowArithmetic.buyer w) % 576 = 136 ∧
        (c + 100 * CGRowArithmetic.buyer w) % 576 = 218 ∧
        (c + 101 * CGRowArithmetic.buyer w) % 576 = 300 ∧
        (c + 102 * CGRowArithmetic.buyer w) % 576 = 382 ∧
        (c + 103 * CGRowArithmetic.buyer w) % 576 = 464 ∧
        (c + 104 * CGRowArithmetic.buyer w) % 576 = 546 ∧
        (c + 105 * CGRowArithmetic.buyer w) % 576 = 52 ∧
        (c + 106 * CGRowArithmetic.buyer w) % 576 = 134 ∧
        (c + 107 * CGRowArithmetic.buyer w) % 576 = 216 ∧
        (c + 108 * CGRowArithmetic.buyer w) % 576 = 298 ∧
        (c + 109 * CGRowArithmetic.buyer w) % 576 = 380 ∧
        (c + 110 * CGRowArithmetic.buyer w) % 576 = 462 ∧
        (c + 111 * CGRowArithmetic.buyer w) % 576 = 544 ∧
        (c + 112 * CGRowArithmetic.buyer w) % 576 = 50 ∧
        (c + 113 * CGRowArithmetic.buyer w) % 576 = 132 ∧
        (c + 114 * CGRowArithmetic.buyer w) % 576 = 214 ∧
        (c + 115 * CGRowArithmetic.buyer w) % 576 = 296 ∧
        (c + 116 * CGRowArithmetic.buyer w) % 576 = 378 ∧
        (c + 117 * CGRowArithmetic.buyer w) % 576 = 460 ∧
        (c + 118 * CGRowArithmetic.buyer w) % 576 = 542 ∧
        (c + 119 * CGRowArithmetic.buyer w) % 576 = 48 ∧
        (c + 120 * CGRowArithmetic.buyer w) % 576 = 130 ∧
        (c + 121 * CGRowArithmetic.buyer w) % 576 = 212 ∧
        (c + 122 * CGRowArithmetic.buyer w) % 576 = 294 ∧
        (c + 123 * CGRowArithmetic.buyer w) % 576 = 376 ∧
        (c + 124 * CGRowArithmetic.buyer w) % 576 = 458 ∧
        (c + 125 * CGRowArithmetic.buyer w) % 576 = 540 ∧
        (c + 126 * CGRowArithmetic.buyer w) % 576 = 46 ∧
        (c + 127 * CGRowArithmetic.buyer w) % 576 = 128 ∧
        (c + 128 * CGRowArithmetic.buyer w) % 576 = 210 ∧
        (c + 129 * CGRowArithmetic.buyer w) % 576 = 292 ∧
        (c + 130 * CGRowArithmetic.buyer w) % 576 = 374 ∧
        (c + 131 * CGRowArithmetic.buyer w) % 576 = 456 ∧
        (c + 132 * CGRowArithmetic.buyer w) % 576 = 538 ∧
        (c + 133 * CGRowArithmetic.buyer w) % 576 = 44 ∧
        (c + 134 * CGRowArithmetic.buyer w) % 576 = 126 ∧
        (c + 135 * CGRowArithmetic.buyer w) % 576 = 208 ∧
        (c + 136 * CGRowArithmetic.buyer w) % 576 = 290 ∧
        (c + 137 * CGRowArithmetic.buyer w) % 576 = 372 ∧
        (c + 138 * CGRowArithmetic.buyer w) % 576 = 454 ∧
        (c + 139 * CGRowArithmetic.buyer w) % 576 = 536 ∧
        (c + 140 * CGRowArithmetic.buyer w) % 576 = 42 ∧
        (c + 141 * CGRowArithmetic.buyer w) % 576 = 124 ∧
        (c + 142 * CGRowArithmetic.buyer w) % 576 = 206 ∧
        (c + 143 * CGRowArithmetic.buyer w) % 576 = 288 ∧
        (c + 144 * CGRowArithmetic.buyer w) % 576 = 370 ∧
        (c + 145 * CGRowArithmetic.buyer w) % 576 = 452 ∧
        (c + 146 * CGRowArithmetic.buyer w) % 576 = 534 ∧
        (c + 147 * CGRowArithmetic.buyer w) % 576 = 40 ∧
        (c + 148 * CGRowArithmetic.buyer w) % 576 = 122 ∧
        (c + 149 * CGRowArithmetic.buyer w) % 576 = 204 ∧
        (c + 150 * CGRowArithmetic.buyer w) % 576 = 286 ∧
        (c + 151 * CGRowArithmetic.buyer w) % 576 = 368 ∧
        (c + 152 * CGRowArithmetic.buyer w) % 576 = 450 ∧
        (c + 153 * CGRowArithmetic.buyer w) % 576 = 532 ∧
        (c + 154 * CGRowArithmetic.buyer w) % 576 = 38 ∧
        (c + 155 * CGRowArithmetic.buyer w) % 576 = 120 ∧
        (c + 156 * CGRowArithmetic.buyer w) % 576 = 202 ∧
        (c + 157 * CGRowArithmetic.buyer w) % 576 = 284 ∧
        (c + 158 * CGRowArithmetic.buyer w) % 576 = 366 ∧
        (c + 159 * CGRowArithmetic.buyer w) % 576 = 448 ∧
        (c + 160 * CGRowArithmetic.buyer w) % 576 = 530 ∧
        (c + 161 * CGRowArithmetic.buyer w) % 576 = 36 ∧
        (c + 162 * CGRowArithmetic.buyer w) % 576 = 118 ∧
        (c + 163 * CGRowArithmetic.buyer w) % 576 = 200 ∧
        (c + 164 * CGRowArithmetic.buyer w) % 576 = 282 ∧
        (c + 165 * CGRowArithmetic.buyer w) % 576 = 364 ∧
        (c + 166 * CGRowArithmetic.buyer w) % 576 = 446 ∧
        (c + 167 * CGRowArithmetic.buyer w) % 576 = 528 ∧
        (c + 168 * CGRowArithmetic.buyer w) % 576 = 34 ∧
        (c + 169 * CGRowArithmetic.buyer w) % 576 = 116 ∧
        (c + 170 * CGRowArithmetic.buyer w) % 576 = 198 ∧
        (c + 171 * CGRowArithmetic.buyer w) % 576 = 280 ∧
        (c + 172 * CGRowArithmetic.buyer w) % 576 = 362 ∧
        (c + 173 * CGRowArithmetic.buyer w) % 576 = 444 ∧
        (c + 174 * CGRowArithmetic.buyer w) % 576 = 526 ∧
        (c + 175 * CGRowArithmetic.buyer w) % 576 = 32 ∧
        (c + 176 * CGRowArithmetic.buyer w) % 576 = 114 ∧
        (c + 177 * CGRowArithmetic.buyer w) % 576 = 196 ∧
        (c + 178 * CGRowArithmetic.buyer w) % 576 = 278 ∧
        (c + 179 * CGRowArithmetic.buyer w) % 576 = 360 ∧
        (c + 180 * CGRowArithmetic.buyer w) % 576 = 442 ∧
        (c + 181 * CGRowArithmetic.buyer w) % 576 = 524 ∧
        (c + 182 * CGRowArithmetic.buyer w) % 576 = 30 ∧
        (c + 183 * CGRowArithmetic.buyer w) % 576 = 112 ∧
        (c + 184 * CGRowArithmetic.buyer w) % 576 = 194 ∧
        (c + 185 * CGRowArithmetic.buyer w) % 576 = 276 ∧
        (c + 186 * CGRowArithmetic.buyer w) % 576 = 358 ∧
        (c + 187 * CGRowArithmetic.buyer w) % 576 = 440 ∧
        (c + 188 * CGRowArithmetic.buyer w) % 576 = 522 ∧
        (c + 189 * CGRowArithmetic.buyer w) % 576 = 28 ∧
        (c + 190 * CGRowArithmetic.buyer w) % 576 = 110 ∧
        (c + 191 * CGRowArithmetic.buyer w) % 576 = 192 ∧
        (c + 192 * CGRowArithmetic.buyer w) % 576 = 274 ∧
        (c + 193 * CGRowArithmetic.buyer w) % 576 = 356 ∧
        (c + 194 * CGRowArithmetic.buyer w) % 576 = 438 ∧
        (c + 195 * CGRowArithmetic.buyer w) % 576 = 520 ∧
        (c + 196 * CGRowArithmetic.buyer w) % 576 = 26 ∧
        (c + 197 * CGRowArithmetic.buyer w) % 576 = 108 ∧
        (c + 198 * CGRowArithmetic.buyer w) % 576 = 190 ∧
        (c + 199 * CGRowArithmetic.buyer w) % 576 = 272 ∧
        (c + 200 * CGRowArithmetic.buyer w) % 576 = 354 ∧
        (c + 201 * CGRowArithmetic.buyer w) % 576 = 436 ∧
        (c + 202 * CGRowArithmetic.buyer w) % 576 = 518 ∧
        (c + 203 * CGRowArithmetic.buyer w) % 576 = 24 ∧
        (c + 204 * CGRowArithmetic.buyer w) % 576 = 106 ∧
        (c + 205 * CGRowArithmetic.buyer w) % 576 = 188 ∧
        (c + 206 * CGRowArithmetic.buyer w) % 576 = 270 ∧
        (c + 207 * CGRowArithmetic.buyer w) % 576 = 352 ∧
        (c + 208 * CGRowArithmetic.buyer w) % 576 = 434 ∧
        (c + 209 * CGRowArithmetic.buyer w) % 576 = 516 ∧
        (c + 210 * CGRowArithmetic.buyer w) % 576 = 22 ∧
        (c + 211 * CGRowArithmetic.buyer w) % 576 = 104 ∧
        (c + 212 * CGRowArithmetic.buyer w) % 576 = 186 ∧
        (c + 213 * CGRowArithmetic.buyer w) % 576 = 268 ∧
        (c + 214 * CGRowArithmetic.buyer w) % 576 = 350 ∧
        (c + 215 * CGRowArithmetic.buyer w) % 576 = 432 ∧
        (c + 216 * CGRowArithmetic.buyer w) % 576 = 514 ∧
        (c + 217 * CGRowArithmetic.buyer w) % 576 = 20 ∧
        (c + 218 * CGRowArithmetic.buyer w) % 576 = 102 ∧
        (c + 219 * CGRowArithmetic.buyer w) % 576 = 184 ∧
        (c + 220 * CGRowArithmetic.buyer w) % 576 = 266 ∧
        (c + 221 * CGRowArithmetic.buyer w) % 576 = 348 ∧
        (c + 222 * CGRowArithmetic.buyer w) % 576 = 430 ∧
        (c + 223 * CGRowArithmetic.buyer w) % 576 = 512 ∧
        (c + 224 * CGRowArithmetic.buyer w) % 576 = 18 ∧
        (c + 225 * CGRowArithmetic.buyer w) % 576 = 100 ∧
        (c + 226 * CGRowArithmetic.buyer w) % 576 = 182 ∧
        (c + 227 * CGRowArithmetic.buyer w) % 576 = 264 ∧
        (c + 228 * CGRowArithmetic.buyer w) % 576 = 346 ∧
        (c + 229 * CGRowArithmetic.buyer w) % 576 = 428 ∧
        (c + 230 * CGRowArithmetic.buyer w) % 576 = 510 ∧
        (c + 231 * CGRowArithmetic.buyer w) % 576 = 16) ∨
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
        (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 ∧
        (c + 84 * CGRowArithmetic.buyer w) % 576 = 58 ∧
        (c + 85 * CGRowArithmetic.buyer w) % 576 = 140 ∧
        (c + 86 * CGRowArithmetic.buyer w) % 576 = 222 ∧
        (c + 87 * CGRowArithmetic.buyer w) % 576 = 304 ∧
        (c + 88 * CGRowArithmetic.buyer w) % 576 = 386 ∧
        (c + 89 * CGRowArithmetic.buyer w) % 576 = 468 ∧
        (c + 90 * CGRowArithmetic.buyer w) % 576 = 550 ∧
        (c + 91 * CGRowArithmetic.buyer w) % 576 = 56 ∧
        (c + 92 * CGRowArithmetic.buyer w) % 576 = 138 ∧
        (c + 93 * CGRowArithmetic.buyer w) % 576 = 220 ∧
        (c + 94 * CGRowArithmetic.buyer w) % 576 = 302 ∧
        (c + 95 * CGRowArithmetic.buyer w) % 576 = 384 ∧
        (c + 96 * CGRowArithmetic.buyer w) % 576 = 466 ∧
        (c + 97 * CGRowArithmetic.buyer w) % 576 = 548 ∧
        (c + 98 * CGRowArithmetic.buyer w) % 576 = 54 ∧
        (c + 99 * CGRowArithmetic.buyer w) % 576 = 136 ∧
        (c + 100 * CGRowArithmetic.buyer w) % 576 = 218 ∧
        (c + 101 * CGRowArithmetic.buyer w) % 576 = 300 ∧
        (c + 102 * CGRowArithmetic.buyer w) % 576 = 382 ∧
        (c + 103 * CGRowArithmetic.buyer w) % 576 = 464 ∧
        (c + 104 * CGRowArithmetic.buyer w) % 576 = 546 ∧
        (c + 105 * CGRowArithmetic.buyer w) % 576 = 52 ∧
        (c + 106 * CGRowArithmetic.buyer w) % 576 = 134 ∧
        (c + 107 * CGRowArithmetic.buyer w) % 576 = 216 ∧
        (c + 108 * CGRowArithmetic.buyer w) % 576 = 298 ∧
        (c + 109 * CGRowArithmetic.buyer w) % 576 = 380 ∧
        (c + 110 * CGRowArithmetic.buyer w) % 576 = 462 ∧
        (c + 111 * CGRowArithmetic.buyer w) % 576 = 544 ∧
        (c + 112 * CGRowArithmetic.buyer w) % 576 = 50 ∧
        (c + 113 * CGRowArithmetic.buyer w) % 576 = 132 ∧
        (c + 114 * CGRowArithmetic.buyer w) % 576 = 214 ∧
        (c + 115 * CGRowArithmetic.buyer w) % 576 = 296 ∧
        (c + 116 * CGRowArithmetic.buyer w) % 576 = 378 ∧
        (c + 117 * CGRowArithmetic.buyer w) % 576 = 460 ∧
        (c + 118 * CGRowArithmetic.buyer w) % 576 = 542 ∧
        (c + 119 * CGRowArithmetic.buyer w) % 576 = 48 ∧
        (c + 120 * CGRowArithmetic.buyer w) % 576 = 130 ∧
        (c + 121 * CGRowArithmetic.buyer w) % 576 = 212 ∧
        (c + 122 * CGRowArithmetic.buyer w) % 576 = 294 ∧
        (c + 123 * CGRowArithmetic.buyer w) % 576 = 376 ∧
        (c + 124 * CGRowArithmetic.buyer w) % 576 = 458 ∧
        (c + 125 * CGRowArithmetic.buyer w) % 576 = 540 ∧
        (c + 126 * CGRowArithmetic.buyer w) % 576 = 46 ∧
        (c + 127 * CGRowArithmetic.buyer w) % 576 = 128 ∧
        (c + 128 * CGRowArithmetic.buyer w) % 576 = 210 ∧
        (c + 129 * CGRowArithmetic.buyer w) % 576 = 292 ∧
        (c + 130 * CGRowArithmetic.buyer w) % 576 = 374 ∧
        (c + 131 * CGRowArithmetic.buyer w) % 576 = 456 ∧
        (c + 132 * CGRowArithmetic.buyer w) % 576 = 538 ∧
        (c + 133 * CGRowArithmetic.buyer w) % 576 = 44 ∧
        (c + 134 * CGRowArithmetic.buyer w) % 576 = 126 ∧
        (c + 135 * CGRowArithmetic.buyer w) % 576 = 208 ∧
        (c + 136 * CGRowArithmetic.buyer w) % 576 = 290 ∧
        (c + 137 * CGRowArithmetic.buyer w) % 576 = 372 ∧
        (c + 138 * CGRowArithmetic.buyer w) % 576 = 454 ∧
        (c + 139 * CGRowArithmetic.buyer w) % 576 = 536 ∧
        (c + 140 * CGRowArithmetic.buyer w) % 576 = 42 ∧
        (c + 141 * CGRowArithmetic.buyer w) % 576 = 124 ∧
        (c + 142 * CGRowArithmetic.buyer w) % 576 = 206 ∧
        (c + 143 * CGRowArithmetic.buyer w) % 576 = 288 ∧
        (c + 144 * CGRowArithmetic.buyer w) % 576 = 370 ∧
        (c + 145 * CGRowArithmetic.buyer w) % 576 = 452 ∧
        (c + 146 * CGRowArithmetic.buyer w) % 576 = 534 ∧
        (c + 147 * CGRowArithmetic.buyer w) % 576 = 40 ∧
        (c + 148 * CGRowArithmetic.buyer w) % 576 = 122 ∧
        (c + 149 * CGRowArithmetic.buyer w) % 576 = 204 ∧
        (c + 150 * CGRowArithmetic.buyer w) % 576 = 286 ∧
        (c + 151 * CGRowArithmetic.buyer w) % 576 = 368 ∧
        (c + 152 * CGRowArithmetic.buyer w) % 576 = 450 ∧
        (c + 153 * CGRowArithmetic.buyer w) % 576 = 532 ∧
        (c + 154 * CGRowArithmetic.buyer w) % 576 = 38 ∧
        (c + 155 * CGRowArithmetic.buyer w) % 576 = 120 ∧
        (c + 156 * CGRowArithmetic.buyer w) % 576 = 202 ∧
        (c + 157 * CGRowArithmetic.buyer w) % 576 = 284 ∧
        (c + 158 * CGRowArithmetic.buyer w) % 576 = 366 ∧
        (c + 159 * CGRowArithmetic.buyer w) % 576 = 448 ∧
        (c + 160 * CGRowArithmetic.buyer w) % 576 = 530 ∧
        (c + 161 * CGRowArithmetic.buyer w) % 576 = 36 ∧
        (c + 162 * CGRowArithmetic.buyer w) % 576 = 118 ∧
        (c + 163 * CGRowArithmetic.buyer w) % 576 = 200 ∧
        (c + 164 * CGRowArithmetic.buyer w) % 576 = 282 ∧
        (c + 165 * CGRowArithmetic.buyer w) % 576 = 364 ∧
        (c + 166 * CGRowArithmetic.buyer w) % 576 = 446 ∧
        (c + 167 * CGRowArithmetic.buyer w) % 576 = 528 ∧
        (c + 168 * CGRowArithmetic.buyer w) % 576 = 34 ∧
        (c + 169 * CGRowArithmetic.buyer w) % 576 = 116 ∧
        (c + 170 * CGRowArithmetic.buyer w) % 576 = 198 ∧
        (c + 171 * CGRowArithmetic.buyer w) % 576 = 280 ∧
        (c + 172 * CGRowArithmetic.buyer w) % 576 = 362 ∧
        (c + 173 * CGRowArithmetic.buyer w) % 576 = 444 ∧
        (c + 174 * CGRowArithmetic.buyer w) % 576 = 526 ∧
        (c + 175 * CGRowArithmetic.buyer w) % 576 = 32 ∧
        (c + 176 * CGRowArithmetic.buyer w) % 576 = 114 ∧
        (c + 177 * CGRowArithmetic.buyer w) % 576 = 196 ∧
        (c + 178 * CGRowArithmetic.buyer w) % 576 = 278 ∧
        (c + 179 * CGRowArithmetic.buyer w) % 576 = 360 ∧
        (c + 180 * CGRowArithmetic.buyer w) % 576 = 442 ∧
        (c + 181 * CGRowArithmetic.buyer w) % 576 = 524 ∧
        (c + 182 * CGRowArithmetic.buyer w) % 576 = 30 ∧
        (c + 183 * CGRowArithmetic.buyer w) % 576 = 112 ∧
        (c + 184 * CGRowArithmetic.buyer w) % 576 = 194 ∧
        (c + 185 * CGRowArithmetic.buyer w) % 576 = 276 ∧
        (c + 186 * CGRowArithmetic.buyer w) % 576 = 358 ∧
        (c + 187 * CGRowArithmetic.buyer w) % 576 = 440 ∧
        (c + 188 * CGRowArithmetic.buyer w) % 576 = 522 ∧
        (c + 189 * CGRowArithmetic.buyer w) % 576 = 28 ∧
        (c + 190 * CGRowArithmetic.buyer w) % 576 = 110 ∧
        (c + 191 * CGRowArithmetic.buyer w) % 576 = 192 ∧
        (c + 192 * CGRowArithmetic.buyer w) % 576 = 274 ∧
        (c + 193 * CGRowArithmetic.buyer w) % 576 = 356 ∧
        (c + 194 * CGRowArithmetic.buyer w) % 576 = 438 ∧
        (c + 195 * CGRowArithmetic.buyer w) % 576 = 520 ∧
        (c + 196 * CGRowArithmetic.buyer w) % 576 = 26 ∧
        (c + 197 * CGRowArithmetic.buyer w) % 576 = 108 ∧
        (c + 198 * CGRowArithmetic.buyer w) % 576 = 190 ∧
        (c + 199 * CGRowArithmetic.buyer w) % 576 = 272 ∧
        (c + 200 * CGRowArithmetic.buyer w) % 576 = 354 ∧
        (c + 201 * CGRowArithmetic.buyer w) % 576 = 436 ∧
        (c + 202 * CGRowArithmetic.buyer w) % 576 = 518 ∧
        (c + 203 * CGRowArithmetic.buyer w) % 576 = 24 ∧
        (c + 204 * CGRowArithmetic.buyer w) % 576 = 106 ∧
        (c + 205 * CGRowArithmetic.buyer w) % 576 = 188 ∧
        (c + 206 * CGRowArithmetic.buyer w) % 576 = 270 ∧
        (c + 207 * CGRowArithmetic.buyer w) % 576 = 352 ∧
        (c + 208 * CGRowArithmetic.buyer w) % 576 = 434 ∧
        (c + 209 * CGRowArithmetic.buyer w) % 576 = 516 ∧
        (c + 210 * CGRowArithmetic.buyer w) % 576 = 22 ∧
        (c + 211 * CGRowArithmetic.buyer w) % 576 = 104 ∧
        (c + 212 * CGRowArithmetic.buyer w) % 576 = 186 ∧
        (c + 213 * CGRowArithmetic.buyer w) % 576 = 268 ∧
        (c + 214 * CGRowArithmetic.buyer w) % 576 = 350 ∧
        (c + 215 * CGRowArithmetic.buyer w) % 576 = 432 ∧
        (c + 216 * CGRowArithmetic.buyer w) % 576 = 514 ∧
        (c + 217 * CGRowArithmetic.buyer w) % 576 = 20 ∧
        (c + 218 * CGRowArithmetic.buyer w) % 576 = 102 ∧
        (c + 219 * CGRowArithmetic.buyer w) % 576 = 184 ∧
        (c + 220 * CGRowArithmetic.buyer w) % 576 = 266 ∧
        (c + 221 * CGRowArithmetic.buyer w) % 576 = 348 ∧
        (c + 222 * CGRowArithmetic.buyer w) % 576 = 430 ∧
        (c + 223 * CGRowArithmetic.buyer w) % 576 = 512 ∧
        (c + 224 * CGRowArithmetic.buyer w) % 576 = 18 ∧
        (c + 225 * CGRowArithmetic.buyer w) % 576 = 100 ∧
        (c + 226 * CGRowArithmetic.buyer w) % 576 = 182 ∧
        (c + 227 * CGRowArithmetic.buyer w) % 576 = 264 ∧
        (c + 228 * CGRowArithmetic.buyer w) % 576 = 346 ∧
        (c + 229 * CGRowArithmetic.buyer w) % 576 = 428 ∧
        (c + 230 * CGRowArithmetic.buyer w) % 576 = 510 ∧
        (c + 231 * CGRowArithmetic.buyer w) % 576 = 16) ∨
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
        (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 ∧
        (c + 84 * CGRowArithmetic.buyer w) % 576 = 58 ∧
        (c + 85 * CGRowArithmetic.buyer w) % 576 = 140 ∧
        (c + 86 * CGRowArithmetic.buyer w) % 576 = 222 ∧
        (c + 87 * CGRowArithmetic.buyer w) % 576 = 304 ∧
        (c + 88 * CGRowArithmetic.buyer w) % 576 = 386 ∧
        (c + 89 * CGRowArithmetic.buyer w) % 576 = 468 ∧
        (c + 90 * CGRowArithmetic.buyer w) % 576 = 550 ∧
        (c + 91 * CGRowArithmetic.buyer w) % 576 = 56 ∧
        (c + 92 * CGRowArithmetic.buyer w) % 576 = 138 ∧
        (c + 93 * CGRowArithmetic.buyer w) % 576 = 220 ∧
        (c + 94 * CGRowArithmetic.buyer w) % 576 = 302 ∧
        (c + 95 * CGRowArithmetic.buyer w) % 576 = 384 ∧
        (c + 96 * CGRowArithmetic.buyer w) % 576 = 466 ∧
        (c + 97 * CGRowArithmetic.buyer w) % 576 = 548 ∧
        (c + 98 * CGRowArithmetic.buyer w) % 576 = 54 ∧
        (c + 99 * CGRowArithmetic.buyer w) % 576 = 136 ∧
        (c + 100 * CGRowArithmetic.buyer w) % 576 = 218 ∧
        (c + 101 * CGRowArithmetic.buyer w) % 576 = 300 ∧
        (c + 102 * CGRowArithmetic.buyer w) % 576 = 382 ∧
        (c + 103 * CGRowArithmetic.buyer w) % 576 = 464 ∧
        (c + 104 * CGRowArithmetic.buyer w) % 576 = 546 ∧
        (c + 105 * CGRowArithmetic.buyer w) % 576 = 52 ∧
        (c + 106 * CGRowArithmetic.buyer w) % 576 = 134 ∧
        (c + 107 * CGRowArithmetic.buyer w) % 576 = 216 ∧
        (c + 108 * CGRowArithmetic.buyer w) % 576 = 298 ∧
        (c + 109 * CGRowArithmetic.buyer w) % 576 = 380 ∧
        (c + 110 * CGRowArithmetic.buyer w) % 576 = 462 ∧
        (c + 111 * CGRowArithmetic.buyer w) % 576 = 544 ∧
        (c + 112 * CGRowArithmetic.buyer w) % 576 = 50 ∧
        (c + 113 * CGRowArithmetic.buyer w) % 576 = 132 ∧
        (c + 114 * CGRowArithmetic.buyer w) % 576 = 214 ∧
        (c + 115 * CGRowArithmetic.buyer w) % 576 = 296 ∧
        (c + 116 * CGRowArithmetic.buyer w) % 576 = 378 ∧
        (c + 117 * CGRowArithmetic.buyer w) % 576 = 460 ∧
        (c + 118 * CGRowArithmetic.buyer w) % 576 = 542 ∧
        (c + 119 * CGRowArithmetic.buyer w) % 576 = 48 ∧
        (c + 120 * CGRowArithmetic.buyer w) % 576 = 130 ∧
        (c + 121 * CGRowArithmetic.buyer w) % 576 = 212 ∧
        (c + 122 * CGRowArithmetic.buyer w) % 576 = 294 ∧
        (c + 123 * CGRowArithmetic.buyer w) % 576 = 376 ∧
        (c + 124 * CGRowArithmetic.buyer w) % 576 = 458 ∧
        (c + 125 * CGRowArithmetic.buyer w) % 576 = 540 ∧
        (c + 126 * CGRowArithmetic.buyer w) % 576 = 46 ∧
        (c + 127 * CGRowArithmetic.buyer w) % 576 = 128 ∧
        (c + 128 * CGRowArithmetic.buyer w) % 576 = 210 ∧
        (c + 129 * CGRowArithmetic.buyer w) % 576 = 292 ∧
        (c + 130 * CGRowArithmetic.buyer w) % 576 = 374 ∧
        (c + 131 * CGRowArithmetic.buyer w) % 576 = 456 ∧
        (c + 132 * CGRowArithmetic.buyer w) % 576 = 538 ∧
        (c + 133 * CGRowArithmetic.buyer w) % 576 = 44 ∧
        (c + 134 * CGRowArithmetic.buyer w) % 576 = 126 ∧
        (c + 135 * CGRowArithmetic.buyer w) % 576 = 208 ∧
        (c + 136 * CGRowArithmetic.buyer w) % 576 = 290 ∧
        (c + 137 * CGRowArithmetic.buyer w) % 576 = 372 ∧
        (c + 138 * CGRowArithmetic.buyer w) % 576 = 454 ∧
        (c + 139 * CGRowArithmetic.buyer w) % 576 = 536 ∧
        (c + 140 * CGRowArithmetic.buyer w) % 576 = 42 ∧
        (c + 141 * CGRowArithmetic.buyer w) % 576 = 124 ∧
        (c + 142 * CGRowArithmetic.buyer w) % 576 = 206 ∧
        (c + 143 * CGRowArithmetic.buyer w) % 576 = 288 ∧
        (c + 144 * CGRowArithmetic.buyer w) % 576 = 370 ∧
        (c + 145 * CGRowArithmetic.buyer w) % 576 = 452 ∧
        (c + 146 * CGRowArithmetic.buyer w) % 576 = 534 ∧
        (c + 147 * CGRowArithmetic.buyer w) % 576 = 40 ∧
        (c + 148 * CGRowArithmetic.buyer w) % 576 = 122 ∧
        (c + 149 * CGRowArithmetic.buyer w) % 576 = 204 ∧
        (c + 150 * CGRowArithmetic.buyer w) % 576 = 286 ∧
        (c + 151 * CGRowArithmetic.buyer w) % 576 = 368 ∧
        (c + 152 * CGRowArithmetic.buyer w) % 576 = 450 ∧
        (c + 153 * CGRowArithmetic.buyer w) % 576 = 532 ∧
        (c + 154 * CGRowArithmetic.buyer w) % 576 = 38 ∧
        (c + 155 * CGRowArithmetic.buyer w) % 576 = 120 ∧
        (c + 156 * CGRowArithmetic.buyer w) % 576 = 202 ∧
        (c + 157 * CGRowArithmetic.buyer w) % 576 = 284 ∧
        (c + 158 * CGRowArithmetic.buyer w) % 576 = 366 ∧
        (c + 159 * CGRowArithmetic.buyer w) % 576 = 448 ∧
        (c + 160 * CGRowArithmetic.buyer w) % 576 = 530 ∧
        (c + 161 * CGRowArithmetic.buyer w) % 576 = 36 ∧
        (c + 162 * CGRowArithmetic.buyer w) % 576 = 118 ∧
        (c + 163 * CGRowArithmetic.buyer w) % 576 = 200 ∧
        (c + 164 * CGRowArithmetic.buyer w) % 576 = 282 ∧
        (c + 165 * CGRowArithmetic.buyer w) % 576 = 364 ∧
        (c + 166 * CGRowArithmetic.buyer w) % 576 = 446 ∧
        (c + 167 * CGRowArithmetic.buyer w) % 576 = 528 ∧
        (c + 168 * CGRowArithmetic.buyer w) % 576 = 34 ∧
        (c + 169 * CGRowArithmetic.buyer w) % 576 = 116 ∧
        (c + 170 * CGRowArithmetic.buyer w) % 576 = 198 ∧
        (c + 171 * CGRowArithmetic.buyer w) % 576 = 280 ∧
        (c + 172 * CGRowArithmetic.buyer w) % 576 = 362 ∧
        (c + 173 * CGRowArithmetic.buyer w) % 576 = 444 ∧
        (c + 174 * CGRowArithmetic.buyer w) % 576 = 526 ∧
        (c + 175 * CGRowArithmetic.buyer w) % 576 = 32 ∧
        (c + 176 * CGRowArithmetic.buyer w) % 576 = 114 ∧
        (c + 177 * CGRowArithmetic.buyer w) % 576 = 196 ∧
        (c + 178 * CGRowArithmetic.buyer w) % 576 = 278 ∧
        (c + 179 * CGRowArithmetic.buyer w) % 576 = 360 ∧
        (c + 180 * CGRowArithmetic.buyer w) % 576 = 442 ∧
        (c + 181 * CGRowArithmetic.buyer w) % 576 = 524 ∧
        (c + 182 * CGRowArithmetic.buyer w) % 576 = 30 ∧
        (c + 183 * CGRowArithmetic.buyer w) % 576 = 112 ∧
        (c + 184 * CGRowArithmetic.buyer w) % 576 = 194 ∧
        (c + 185 * CGRowArithmetic.buyer w) % 576 = 276 ∧
        (c + 186 * CGRowArithmetic.buyer w) % 576 = 358 ∧
        (c + 187 * CGRowArithmetic.buyer w) % 576 = 440 ∧
        (c + 188 * CGRowArithmetic.buyer w) % 576 = 522 ∧
        (c + 189 * CGRowArithmetic.buyer w) % 576 = 28 ∧
        (c + 190 * CGRowArithmetic.buyer w) % 576 = 110 ∧
        (c + 191 * CGRowArithmetic.buyer w) % 576 = 192 ∧
        (c + 192 * CGRowArithmetic.buyer w) % 576 = 274 ∧
        (c + 193 * CGRowArithmetic.buyer w) % 576 = 356 ∧
        (c + 194 * CGRowArithmetic.buyer w) % 576 = 438 ∧
        (c + 195 * CGRowArithmetic.buyer w) % 576 = 520 ∧
        (c + 196 * CGRowArithmetic.buyer w) % 576 = 26 ∧
        (c + 197 * CGRowArithmetic.buyer w) % 576 = 108 ∧
        (c + 198 * CGRowArithmetic.buyer w) % 576 = 190 ∧
        (c + 199 * CGRowArithmetic.buyer w) % 576 = 272 ∧
        (c + 200 * CGRowArithmetic.buyer w) % 576 = 354 ∧
        (c + 201 * CGRowArithmetic.buyer w) % 576 = 436 ∧
        (c + 202 * CGRowArithmetic.buyer w) % 576 = 518 ∧
        (c + 203 * CGRowArithmetic.buyer w) % 576 = 24 ∧
        (c + 204 * CGRowArithmetic.buyer w) % 576 = 106 ∧
        (c + 205 * CGRowArithmetic.buyer w) % 576 = 188 ∧
        (c + 206 * CGRowArithmetic.buyer w) % 576 = 270 ∧
        (c + 207 * CGRowArithmetic.buyer w) % 576 = 352 ∧
        (c + 208 * CGRowArithmetic.buyer w) % 576 = 434 ∧
        (c + 209 * CGRowArithmetic.buyer w) % 576 = 516 ∧
        (c + 210 * CGRowArithmetic.buyer w) % 576 = 22 ∧
        (c + 211 * CGRowArithmetic.buyer w) % 576 = 104 ∧
        (c + 212 * CGRowArithmetic.buyer w) % 576 = 186 ∧
        (c + 213 * CGRowArithmetic.buyer w) % 576 = 268 ∧
        (c + 214 * CGRowArithmetic.buyer w) % 576 = 350 ∧
        (c + 215 * CGRowArithmetic.buyer w) % 576 = 432 ∧
        (c + 216 * CGRowArithmetic.buyer w) % 576 = 514 ∧
        (c + 217 * CGRowArithmetic.buyer w) % 576 = 20 ∧
        (c + 218 * CGRowArithmetic.buyer w) % 576 = 102 ∧
        (c + 219 * CGRowArithmetic.buyer w) % 576 = 184 ∧
        (c + 220 * CGRowArithmetic.buyer w) % 576 = 266 ∧
        (c + 221 * CGRowArithmetic.buyer w) % 576 = 348 ∧
        (c + 222 * CGRowArithmetic.buyer w) % 576 = 430 ∧
        (c + 223 * CGRowArithmetic.buyer w) % 576 = 512 ∧
        (c + 224 * CGRowArithmetic.buyer w) % 576 = 18 ∧
        (c + 225 * CGRowArithmetic.buyer w) % 576 = 100 ∧
        (c + 226 * CGRowArithmetic.buyer w) % 576 = 182 ∧
        (c + 227 * CGRowArithmetic.buyer w) % 576 = 264 ∧
        (c + 228 * CGRowArithmetic.buyer w) % 576 = 346 ∧
        (c + 229 * CGRowArithmetic.buyer w) % 576 = 428 ∧
        (c + 230 * CGRowArithmetic.buyer w) % 576 = 510 ∧
        (c + 231 * CGRowArithmetic.buyer w) % 576 = 16) ∨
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
        (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 ∧
        (c + 84 * CGRowArithmetic.buyer w) % 576 = 58 ∧
        (c + 85 * CGRowArithmetic.buyer w) % 576 = 140 ∧
        (c + 86 * CGRowArithmetic.buyer w) % 576 = 222 ∧
        (c + 87 * CGRowArithmetic.buyer w) % 576 = 304 ∧
        (c + 88 * CGRowArithmetic.buyer w) % 576 = 386 ∧
        (c + 89 * CGRowArithmetic.buyer w) % 576 = 468 ∧
        (c + 90 * CGRowArithmetic.buyer w) % 576 = 550 ∧
        (c + 91 * CGRowArithmetic.buyer w) % 576 = 56 ∧
        (c + 92 * CGRowArithmetic.buyer w) % 576 = 138 ∧
        (c + 93 * CGRowArithmetic.buyer w) % 576 = 220 ∧
        (c + 94 * CGRowArithmetic.buyer w) % 576 = 302 ∧
        (c + 95 * CGRowArithmetic.buyer w) % 576 = 384 ∧
        (c + 96 * CGRowArithmetic.buyer w) % 576 = 466 ∧
        (c + 97 * CGRowArithmetic.buyer w) % 576 = 548 ∧
        (c + 98 * CGRowArithmetic.buyer w) % 576 = 54 ∧
        (c + 99 * CGRowArithmetic.buyer w) % 576 = 136 ∧
        (c + 100 * CGRowArithmetic.buyer w) % 576 = 218 ∧
        (c + 101 * CGRowArithmetic.buyer w) % 576 = 300 ∧
        (c + 102 * CGRowArithmetic.buyer w) % 576 = 382 ∧
        (c + 103 * CGRowArithmetic.buyer w) % 576 = 464 ∧
        (c + 104 * CGRowArithmetic.buyer w) % 576 = 546 ∧
        (c + 105 * CGRowArithmetic.buyer w) % 576 = 52 ∧
        (c + 106 * CGRowArithmetic.buyer w) % 576 = 134 ∧
        (c + 107 * CGRowArithmetic.buyer w) % 576 = 216 ∧
        (c + 108 * CGRowArithmetic.buyer w) % 576 = 298 ∧
        (c + 109 * CGRowArithmetic.buyer w) % 576 = 380 ∧
        (c + 110 * CGRowArithmetic.buyer w) % 576 = 462 ∧
        (c + 111 * CGRowArithmetic.buyer w) % 576 = 544 ∧
        (c + 112 * CGRowArithmetic.buyer w) % 576 = 50 ∧
        (c + 113 * CGRowArithmetic.buyer w) % 576 = 132 ∧
        (c + 114 * CGRowArithmetic.buyer w) % 576 = 214 ∧
        (c + 115 * CGRowArithmetic.buyer w) % 576 = 296 ∧
        (c + 116 * CGRowArithmetic.buyer w) % 576 = 378 ∧
        (c + 117 * CGRowArithmetic.buyer w) % 576 = 460 ∧
        (c + 118 * CGRowArithmetic.buyer w) % 576 = 542 ∧
        (c + 119 * CGRowArithmetic.buyer w) % 576 = 48 ∧
        (c + 120 * CGRowArithmetic.buyer w) % 576 = 130 ∧
        (c + 121 * CGRowArithmetic.buyer w) % 576 = 212 ∧
        (c + 122 * CGRowArithmetic.buyer w) % 576 = 294 ∧
        (c + 123 * CGRowArithmetic.buyer w) % 576 = 376 ∧
        (c + 124 * CGRowArithmetic.buyer w) % 576 = 458 ∧
        (c + 125 * CGRowArithmetic.buyer w) % 576 = 540 ∧
        (c + 126 * CGRowArithmetic.buyer w) % 576 = 46 ∧
        (c + 127 * CGRowArithmetic.buyer w) % 576 = 128 ∧
        (c + 128 * CGRowArithmetic.buyer w) % 576 = 210 ∧
        (c + 129 * CGRowArithmetic.buyer w) % 576 = 292 ∧
        (c + 130 * CGRowArithmetic.buyer w) % 576 = 374 ∧
        (c + 131 * CGRowArithmetic.buyer w) % 576 = 456 ∧
        (c + 132 * CGRowArithmetic.buyer w) % 576 = 538 ∧
        (c + 133 * CGRowArithmetic.buyer w) % 576 = 44 ∧
        (c + 134 * CGRowArithmetic.buyer w) % 576 = 126 ∧
        (c + 135 * CGRowArithmetic.buyer w) % 576 = 208 ∧
        (c + 136 * CGRowArithmetic.buyer w) % 576 = 290 ∧
        (c + 137 * CGRowArithmetic.buyer w) % 576 = 372 ∧
        (c + 138 * CGRowArithmetic.buyer w) % 576 = 454 ∧
        (c + 139 * CGRowArithmetic.buyer w) % 576 = 536 ∧
        (c + 140 * CGRowArithmetic.buyer w) % 576 = 42 ∧
        (c + 141 * CGRowArithmetic.buyer w) % 576 = 124 ∧
        (c + 142 * CGRowArithmetic.buyer w) % 576 = 206 ∧
        (c + 143 * CGRowArithmetic.buyer w) % 576 = 288 ∧
        (c + 144 * CGRowArithmetic.buyer w) % 576 = 370 ∧
        (c + 145 * CGRowArithmetic.buyer w) % 576 = 452 ∧
        (c + 146 * CGRowArithmetic.buyer w) % 576 = 534 ∧
        (c + 147 * CGRowArithmetic.buyer w) % 576 = 40 ∧
        (c + 148 * CGRowArithmetic.buyer w) % 576 = 122 ∧
        (c + 149 * CGRowArithmetic.buyer w) % 576 = 204 ∧
        (c + 150 * CGRowArithmetic.buyer w) % 576 = 286 ∧
        (c + 151 * CGRowArithmetic.buyer w) % 576 = 368 ∧
        (c + 152 * CGRowArithmetic.buyer w) % 576 = 450 ∧
        (c + 153 * CGRowArithmetic.buyer w) % 576 = 532 ∧
        (c + 154 * CGRowArithmetic.buyer w) % 576 = 38 ∧
        (c + 155 * CGRowArithmetic.buyer w) % 576 = 120 ∧
        (c + 156 * CGRowArithmetic.buyer w) % 576 = 202 ∧
        (c + 157 * CGRowArithmetic.buyer w) % 576 = 284 ∧
        (c + 158 * CGRowArithmetic.buyer w) % 576 = 366 ∧
        (c + 159 * CGRowArithmetic.buyer w) % 576 = 448 ∧
        (c + 160 * CGRowArithmetic.buyer w) % 576 = 530 ∧
        (c + 161 * CGRowArithmetic.buyer w) % 576 = 36 ∧
        (c + 162 * CGRowArithmetic.buyer w) % 576 = 118 ∧
        (c + 163 * CGRowArithmetic.buyer w) % 576 = 200 ∧
        (c + 164 * CGRowArithmetic.buyer w) % 576 = 282 ∧
        (c + 165 * CGRowArithmetic.buyer w) % 576 = 364 ∧
        (c + 166 * CGRowArithmetic.buyer w) % 576 = 446 ∧
        (c + 167 * CGRowArithmetic.buyer w) % 576 = 528 ∧
        (c + 168 * CGRowArithmetic.buyer w) % 576 = 34 ∧
        (c + 169 * CGRowArithmetic.buyer w) % 576 = 116 ∧
        (c + 170 * CGRowArithmetic.buyer w) % 576 = 198 ∧
        (c + 171 * CGRowArithmetic.buyer w) % 576 = 280 ∧
        (c + 172 * CGRowArithmetic.buyer w) % 576 = 362 ∧
        (c + 173 * CGRowArithmetic.buyer w) % 576 = 444 ∧
        (c + 174 * CGRowArithmetic.buyer w) % 576 = 526 ∧
        (c + 175 * CGRowArithmetic.buyer w) % 576 = 32 ∧
        (c + 176 * CGRowArithmetic.buyer w) % 576 = 114 ∧
        (c + 177 * CGRowArithmetic.buyer w) % 576 = 196 ∧
        (c + 178 * CGRowArithmetic.buyer w) % 576 = 278 ∧
        (c + 179 * CGRowArithmetic.buyer w) % 576 = 360 ∧
        (c + 180 * CGRowArithmetic.buyer w) % 576 = 442 ∧
        (c + 181 * CGRowArithmetic.buyer w) % 576 = 524 ∧
        (c + 182 * CGRowArithmetic.buyer w) % 576 = 30 ∧
        (c + 183 * CGRowArithmetic.buyer w) % 576 = 112 ∧
        (c + 184 * CGRowArithmetic.buyer w) % 576 = 194 ∧
        (c + 185 * CGRowArithmetic.buyer w) % 576 = 276 ∧
        (c + 186 * CGRowArithmetic.buyer w) % 576 = 358 ∧
        (c + 187 * CGRowArithmetic.buyer w) % 576 = 440 ∧
        (c + 188 * CGRowArithmetic.buyer w) % 576 = 522 ∧
        (c + 189 * CGRowArithmetic.buyer w) % 576 = 28 ∧
        (c + 190 * CGRowArithmetic.buyer w) % 576 = 110 ∧
        (c + 191 * CGRowArithmetic.buyer w) % 576 = 192 ∧
        (c + 192 * CGRowArithmetic.buyer w) % 576 = 274 ∧
        (c + 193 * CGRowArithmetic.buyer w) % 576 = 356 ∧
        (c + 194 * CGRowArithmetic.buyer w) % 576 = 438 ∧
        (c + 195 * CGRowArithmetic.buyer w) % 576 = 520 ∧
        (c + 196 * CGRowArithmetic.buyer w) % 576 = 26 ∧
        (c + 197 * CGRowArithmetic.buyer w) % 576 = 108 ∧
        (c + 198 * CGRowArithmetic.buyer w) % 576 = 190 ∧
        (c + 199 * CGRowArithmetic.buyer w) % 576 = 272 ∧
        (c + 200 * CGRowArithmetic.buyer w) % 576 = 354 ∧
        (c + 201 * CGRowArithmetic.buyer w) % 576 = 436 ∧
        (c + 202 * CGRowArithmetic.buyer w) % 576 = 518 ∧
        (c + 203 * CGRowArithmetic.buyer w) % 576 = 24 ∧
        (c + 204 * CGRowArithmetic.buyer w) % 576 = 106 ∧
        (c + 205 * CGRowArithmetic.buyer w) % 576 = 188 ∧
        (c + 206 * CGRowArithmetic.buyer w) % 576 = 270 ∧
        (c + 207 * CGRowArithmetic.buyer w) % 576 = 352 ∧
        (c + 208 * CGRowArithmetic.buyer w) % 576 = 434 ∧
        (c + 209 * CGRowArithmetic.buyer w) % 576 = 516 ∧
        (c + 210 * CGRowArithmetic.buyer w) % 576 = 22 ∧
        (c + 211 * CGRowArithmetic.buyer w) % 576 = 104 ∧
        (c + 212 * CGRowArithmetic.buyer w) % 576 = 186 ∧
        (c + 213 * CGRowArithmetic.buyer w) % 576 = 268 ∧
        (c + 214 * CGRowArithmetic.buyer w) % 576 = 350 ∧
        (c + 215 * CGRowArithmetic.buyer w) % 576 = 432 ∧
        (c + 216 * CGRowArithmetic.buyer w) % 576 = 514 ∧
        (c + 217 * CGRowArithmetic.buyer w) % 576 = 20 ∧
        (c + 218 * CGRowArithmetic.buyer w) % 576 = 102 ∧
        (c + 219 * CGRowArithmetic.buyer w) % 576 = 184 ∧
        (c + 220 * CGRowArithmetic.buyer w) % 576 = 266 ∧
        (c + 221 * CGRowArithmetic.buyer w) % 576 = 348 ∧
        (c + 222 * CGRowArithmetic.buyer w) % 576 = 430 ∧
        (c + 223 * CGRowArithmetic.buyer w) % 576 = 512 ∧
        (c + 224 * CGRowArithmetic.buyer w) % 576 = 18 ∧
        (c + 225 * CGRowArithmetic.buyer w) % 576 = 100 ∧
        (c + 226 * CGRowArithmetic.buyer w) % 576 = 182 ∧
        (c + 227 * CGRowArithmetic.buyer w) % 576 = 264 ∧
        (c + 228 * CGRowArithmetic.buyer w) % 576 = 346 ∧
        (c + 229 * CGRowArithmetic.buyer w) % 576 = 428 ∧
        (c + 230 * CGRowArithmetic.buyer w) % 576 = 510 ∧
        (c + 231 * CGRowArithmetic.buyer w) % 576 = 16) ∨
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
        (c + 83 * CGRowArithmetic.buyer w) % 576 = 552 ∧
        (c + 84 * CGRowArithmetic.buyer w) % 576 = 58 ∧
        (c + 85 * CGRowArithmetic.buyer w) % 576 = 140 ∧
        (c + 86 * CGRowArithmetic.buyer w) % 576 = 222 ∧
        (c + 87 * CGRowArithmetic.buyer w) % 576 = 304 ∧
        (c + 88 * CGRowArithmetic.buyer w) % 576 = 386 ∧
        (c + 89 * CGRowArithmetic.buyer w) % 576 = 468 ∧
        (c + 90 * CGRowArithmetic.buyer w) % 576 = 550 ∧
        (c + 91 * CGRowArithmetic.buyer w) % 576 = 56 ∧
        (c + 92 * CGRowArithmetic.buyer w) % 576 = 138 ∧
        (c + 93 * CGRowArithmetic.buyer w) % 576 = 220 ∧
        (c + 94 * CGRowArithmetic.buyer w) % 576 = 302 ∧
        (c + 95 * CGRowArithmetic.buyer w) % 576 = 384 ∧
        (c + 96 * CGRowArithmetic.buyer w) % 576 = 466 ∧
        (c + 97 * CGRowArithmetic.buyer w) % 576 = 548 ∧
        (c + 98 * CGRowArithmetic.buyer w) % 576 = 54 ∧
        (c + 99 * CGRowArithmetic.buyer w) % 576 = 136 ∧
        (c + 100 * CGRowArithmetic.buyer w) % 576 = 218 ∧
        (c + 101 * CGRowArithmetic.buyer w) % 576 = 300 ∧
        (c + 102 * CGRowArithmetic.buyer w) % 576 = 382 ∧
        (c + 103 * CGRowArithmetic.buyer w) % 576 = 464 ∧
        (c + 104 * CGRowArithmetic.buyer w) % 576 = 546 ∧
        (c + 105 * CGRowArithmetic.buyer w) % 576 = 52 ∧
        (c + 106 * CGRowArithmetic.buyer w) % 576 = 134 ∧
        (c + 107 * CGRowArithmetic.buyer w) % 576 = 216 ∧
        (c + 108 * CGRowArithmetic.buyer w) % 576 = 298 ∧
        (c + 109 * CGRowArithmetic.buyer w) % 576 = 380 ∧
        (c + 110 * CGRowArithmetic.buyer w) % 576 = 462 ∧
        (c + 111 * CGRowArithmetic.buyer w) % 576 = 544 ∧
        (c + 112 * CGRowArithmetic.buyer w) % 576 = 50 ∧
        (c + 113 * CGRowArithmetic.buyer w) % 576 = 132 ∧
        (c + 114 * CGRowArithmetic.buyer w) % 576 = 214 ∧
        (c + 115 * CGRowArithmetic.buyer w) % 576 = 296 ∧
        (c + 116 * CGRowArithmetic.buyer w) % 576 = 378 ∧
        (c + 117 * CGRowArithmetic.buyer w) % 576 = 460 ∧
        (c + 118 * CGRowArithmetic.buyer w) % 576 = 542 ∧
        (c + 119 * CGRowArithmetic.buyer w) % 576 = 48 ∧
        (c + 120 * CGRowArithmetic.buyer w) % 576 = 130 ∧
        (c + 121 * CGRowArithmetic.buyer w) % 576 = 212 ∧
        (c + 122 * CGRowArithmetic.buyer w) % 576 = 294 ∧
        (c + 123 * CGRowArithmetic.buyer w) % 576 = 376 ∧
        (c + 124 * CGRowArithmetic.buyer w) % 576 = 458 ∧
        (c + 125 * CGRowArithmetic.buyer w) % 576 = 540 ∧
        (c + 126 * CGRowArithmetic.buyer w) % 576 = 46 ∧
        (c + 127 * CGRowArithmetic.buyer w) % 576 = 128 ∧
        (c + 128 * CGRowArithmetic.buyer w) % 576 = 210 ∧
        (c + 129 * CGRowArithmetic.buyer w) % 576 = 292 ∧
        (c + 130 * CGRowArithmetic.buyer w) % 576 = 374 ∧
        (c + 131 * CGRowArithmetic.buyer w) % 576 = 456 ∧
        (c + 132 * CGRowArithmetic.buyer w) % 576 = 538 ∧
        (c + 133 * CGRowArithmetic.buyer w) % 576 = 44 ∧
        (c + 134 * CGRowArithmetic.buyer w) % 576 = 126 ∧
        (c + 135 * CGRowArithmetic.buyer w) % 576 = 208 ∧
        (c + 136 * CGRowArithmetic.buyer w) % 576 = 290 ∧
        (c + 137 * CGRowArithmetic.buyer w) % 576 = 372 ∧
        (c + 138 * CGRowArithmetic.buyer w) % 576 = 454 ∧
        (c + 139 * CGRowArithmetic.buyer w) % 576 = 536 ∧
        (c + 140 * CGRowArithmetic.buyer w) % 576 = 42 ∧
        (c + 141 * CGRowArithmetic.buyer w) % 576 = 124 ∧
        (c + 142 * CGRowArithmetic.buyer w) % 576 = 206 ∧
        (c + 143 * CGRowArithmetic.buyer w) % 576 = 288 ∧
        (c + 144 * CGRowArithmetic.buyer w) % 576 = 370 ∧
        (c + 145 * CGRowArithmetic.buyer w) % 576 = 452 ∧
        (c + 146 * CGRowArithmetic.buyer w) % 576 = 534 ∧
        (c + 147 * CGRowArithmetic.buyer w) % 576 = 40 ∧
        (c + 148 * CGRowArithmetic.buyer w) % 576 = 122 ∧
        (c + 149 * CGRowArithmetic.buyer w) % 576 = 204 ∧
        (c + 150 * CGRowArithmetic.buyer w) % 576 = 286 ∧
        (c + 151 * CGRowArithmetic.buyer w) % 576 = 368 ∧
        (c + 152 * CGRowArithmetic.buyer w) % 576 = 450 ∧
        (c + 153 * CGRowArithmetic.buyer w) % 576 = 532 ∧
        (c + 154 * CGRowArithmetic.buyer w) % 576 = 38 ∧
        (c + 155 * CGRowArithmetic.buyer w) % 576 = 120 ∧
        (c + 156 * CGRowArithmetic.buyer w) % 576 = 202 ∧
        (c + 157 * CGRowArithmetic.buyer w) % 576 = 284 ∧
        (c + 158 * CGRowArithmetic.buyer w) % 576 = 366 ∧
        (c + 159 * CGRowArithmetic.buyer w) % 576 = 448 ∧
        (c + 160 * CGRowArithmetic.buyer w) % 576 = 530 ∧
        (c + 161 * CGRowArithmetic.buyer w) % 576 = 36 ∧
        (c + 162 * CGRowArithmetic.buyer w) % 576 = 118 ∧
        (c + 163 * CGRowArithmetic.buyer w) % 576 = 200 ∧
        (c + 164 * CGRowArithmetic.buyer w) % 576 = 282 ∧
        (c + 165 * CGRowArithmetic.buyer w) % 576 = 364 ∧
        (c + 166 * CGRowArithmetic.buyer w) % 576 = 446 ∧
        (c + 167 * CGRowArithmetic.buyer w) % 576 = 528 ∧
        (c + 168 * CGRowArithmetic.buyer w) % 576 = 34 ∧
        (c + 169 * CGRowArithmetic.buyer w) % 576 = 116 ∧
        (c + 170 * CGRowArithmetic.buyer w) % 576 = 198 ∧
        (c + 171 * CGRowArithmetic.buyer w) % 576 = 280 ∧
        (c + 172 * CGRowArithmetic.buyer w) % 576 = 362 ∧
        (c + 173 * CGRowArithmetic.buyer w) % 576 = 444 ∧
        (c + 174 * CGRowArithmetic.buyer w) % 576 = 526 ∧
        (c + 175 * CGRowArithmetic.buyer w) % 576 = 32 ∧
        (c + 176 * CGRowArithmetic.buyer w) % 576 = 114 ∧
        (c + 177 * CGRowArithmetic.buyer w) % 576 = 196 ∧
        (c + 178 * CGRowArithmetic.buyer w) % 576 = 278 ∧
        (c + 179 * CGRowArithmetic.buyer w) % 576 = 360 ∧
        (c + 180 * CGRowArithmetic.buyer w) % 576 = 442 ∧
        (c + 181 * CGRowArithmetic.buyer w) % 576 = 524 ∧
        (c + 182 * CGRowArithmetic.buyer w) % 576 = 30 ∧
        (c + 183 * CGRowArithmetic.buyer w) % 576 = 112 ∧
        (c + 184 * CGRowArithmetic.buyer w) % 576 = 194 ∧
        (c + 185 * CGRowArithmetic.buyer w) % 576 = 276 ∧
        (c + 186 * CGRowArithmetic.buyer w) % 576 = 358 ∧
        (c + 187 * CGRowArithmetic.buyer w) % 576 = 440 ∧
        (c + 188 * CGRowArithmetic.buyer w) % 576 = 522 ∧
        (c + 189 * CGRowArithmetic.buyer w) % 576 = 28 ∧
        (c + 190 * CGRowArithmetic.buyer w) % 576 = 110 ∧
        (c + 191 * CGRowArithmetic.buyer w) % 576 = 192 ∧
        (c + 192 * CGRowArithmetic.buyer w) % 576 = 274 ∧
        (c + 193 * CGRowArithmetic.buyer w) % 576 = 356 ∧
        (c + 194 * CGRowArithmetic.buyer w) % 576 = 438 ∧
        (c + 195 * CGRowArithmetic.buyer w) % 576 = 520 ∧
        (c + 196 * CGRowArithmetic.buyer w) % 576 = 26 ∧
        (c + 197 * CGRowArithmetic.buyer w) % 576 = 108 ∧
        (c + 198 * CGRowArithmetic.buyer w) % 576 = 190 ∧
        (c + 199 * CGRowArithmetic.buyer w) % 576 = 272 ∧
        (c + 200 * CGRowArithmetic.buyer w) % 576 = 354 ∧
        (c + 201 * CGRowArithmetic.buyer w) % 576 = 436 ∧
        (c + 202 * CGRowArithmetic.buyer w) % 576 = 518 ∧
        (c + 203 * CGRowArithmetic.buyer w) % 576 = 24 ∧
        (c + 204 * CGRowArithmetic.buyer w) % 576 = 106 ∧
        (c + 205 * CGRowArithmetic.buyer w) % 576 = 188 ∧
        (c + 206 * CGRowArithmetic.buyer w) % 576 = 270 ∧
        (c + 207 * CGRowArithmetic.buyer w) % 576 = 352 ∧
        (c + 208 * CGRowArithmetic.buyer w) % 576 = 434 ∧
        (c + 209 * CGRowArithmetic.buyer w) % 576 = 516 ∧
        (c + 210 * CGRowArithmetic.buyer w) % 576 = 22 ∧
        (c + 211 * CGRowArithmetic.buyer w) % 576 = 104 ∧
        (c + 212 * CGRowArithmetic.buyer w) % 576 = 186 ∧
        (c + 213 * CGRowArithmetic.buyer w) % 576 = 268 ∧
        (c + 214 * CGRowArithmetic.buyer w) % 576 = 350 ∧
        (c + 215 * CGRowArithmetic.buyer w) % 576 = 432 ∧
        (c + 216 * CGRowArithmetic.buyer w) % 576 = 514 ∧
        (c + 217 * CGRowArithmetic.buyer w) % 576 = 20 ∧
        (c + 218 * CGRowArithmetic.buyer w) % 576 = 102 ∧
        (c + 219 * CGRowArithmetic.buyer w) % 576 = 184 ∧
        (c + 220 * CGRowArithmetic.buyer w) % 576 = 266 ∧
        (c + 221 * CGRowArithmetic.buyer w) % 576 = 348 ∧
        (c + 222 * CGRowArithmetic.buyer w) % 576 = 430 ∧
        (c + 223 * CGRowArithmetic.buyer w) % 576 = 512 ∧
        (c + 224 * CGRowArithmetic.buyer w) % 576 = 18 ∧
        (c + 225 * CGRowArithmetic.buyer w) % 576 = 100 ∧
        (c + 226 * CGRowArithmetic.buyer w) % 576 = 182 ∧
        (c + 227 * CGRowArithmetic.buyer w) % 576 = 264 ∧
        (c + 228 * CGRowArithmetic.buyer w) % 576 = 346 ∧
        (c + 229 * CGRowArithmetic.buyer w) % 576 = 428 ∧
        (c + 230 * CGRowArithmetic.buyer w) % 576 = 510 ∧
        (c + 231 * CGRowArithmetic.buyer w) % 576 = 16) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_cPlus231Buyer576_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_cPlus231Buyer576_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_cPlus231Buyer576_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_cPlus231Buyer576_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_cPlus231Buyer576_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_cPlus231Buyer576_signature_iff
        hit).1 h.1)))))

#print axioms sevenRow_c_add_two_hundred_thirty_one_buyer_mod_576
#print axioms not_cPlus231Buyer576_impossible
#print axioms ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_witnessExists_ownOne_priceDiscountedIff_terminalMatch_cModNine_wMod_cMod576_buyerWindow_buyerMod576_cMod64_buyerMod64_cMod32_buyerMod32_cMod16_buyerMod16_cMod8_buyerMod8_cMod4_buyerMod4_cMod2_buyerMod2_cMod3_buyerMod3_cMod6_buyerMod6_cMod12_buyerMod12_cMod24_buyerMod24_cMod48_buyerMod48_cMod96_buyerMod96_cMod192_buyerMod192_cMod288_buyerMod288_cMod144_buyerMod144_cMod72_buyerMod72_cMod36_buyerMod36_cMod18_buyerMod18_buyerMod9_diff576_sum576_prod576_cPlus2Buyer576_cPlus3Buyer576_cPlus4Buyer576_cPlus5Buyer576_cPlus6Buyer576_cPlus7Buyer576_cPlus8Buyer576_cPlus9Buyer576_cPlus10Buyer576_cPlus11Buyer576_cPlus12Buyer576_cPlus13Buyer576_cPlus14Buyer576_cPlus15Buyer576_cPlus16Buyer576_cPlus17Buyer576_cPlus18Buyer576_cPlus19Buyer576_cPlus20Buyer576_cPlus21Buyer576_cPlus22Buyer576_cPlus23Buyer576_cPlus24Buyer576_cPlus25Buyer576_cPlus26Buyer576_cPlus27Buyer576_cPlus28Buyer576_cPlus29Buyer576_cPlus30Buyer576_cPlus31Buyer576_cPlus32Buyer576_cPlus33Buyer576_cPlus34Buyer576_cPlus35Buyer576_cPlus36Buyer576_cPlus37Buyer576_cPlus38Buyer576_cPlus39Buyer576_cPlus40Buyer576_cPlus41Buyer576_cPlus42Buyer576_cPlus43Buyer576_cPlus44Buyer576_cPlus45Buyer576_cPlus46Buyer576_cPlus47Buyer576_cPlus48Buyer576_cPlus49Buyer576_cPlus50Buyer576_cPlus51Buyer576_cPlus52Buyer576_cPlus53Buyer576_cPlus54Buyer576_cPlus55Buyer576_cPlus56Buyer576_cPlus57Buyer576_cPlus58Buyer576_cPlus59Buyer576_cPlus60Buyer576_cPlus61Buyer576_cPlus62Buyer576_cPlus63Buyer576_cPlus64Buyer576_cPlus65Buyer576_cPlus66Buyer576_cPlus67Buyer576_cPlus68Buyer576_cPlus69Buyer576_cPlus70Buyer576_cPlus71Buyer576_cPlus72Buyer576_cPlus73Buyer576_cPlus74Buyer576_cPlus75Buyer576_cPlus76Buyer576_cPlus77Buyer576_cPlus78Buyer576_cPlus79Buyer576_cPlus80Buyer576_cPlus81Buyer576_cPlus82Buyer576_cPlus83Buyer576_cPlus84Buyer576_cPlus85Buyer576_cPlus86Buyer576_cPlus87Buyer576_cPlus88Buyer576_cPlus89Buyer576_cPlus90Buyer576_cPlus91Buyer576_cPlus92Buyer576_cPlus93Buyer576_cPlus94Buyer576_cPlus95Buyer576_cPlus96Buyer576_cPlus97Buyer576_cPlus98Buyer576_cPlus99Buyer576_cPlus100Buyer576_cPlus101Buyer576_cPlus102Buyer576_cPlus103Buyer576_cPlus104Buyer576_cPlus105Buyer576_cPlus106Buyer576_cPlus107Buyer576_cPlus108Buyer576_cPlus109Buyer576_cPlus110Buyer576_cPlus111Buyer576_cPlus112Buyer576_cPlus113Buyer576_cPlus114Buyer576_cPlus115Buyer576_cPlus116Buyer576_cPlus117Buyer576_cPlus118Buyer576_cPlus119Buyer576_cPlus120Buyer576_cPlus121Buyer576_cPlus122Buyer576_cPlus123Buyer576_cPlus124Buyer576_cPlus125Buyer576_cPlus126Buyer576_cPlus127Buyer576_cPlus128Buyer576_cPlus129Buyer576_cPlus130Buyer576_cPlus131Buyer576_cPlus132Buyer576_cPlus133Buyer576_cPlus134Buyer576_cPlus135Buyer576_cPlus136Buyer576_cPlus137Buyer576_cPlus138Buyer576_cPlus139Buyer576_cPlus140Buyer576_cPlus141Buyer576_cPlus142Buyer576_cPlus143Buyer576_cPlus144Buyer576_cPlus145Buyer576_cPlus146Buyer576_cPlus147Buyer576_cPlus148Buyer576_cPlus149Buyer576_cPlus150Buyer576_cPlus151Buyer576_cPlus152Buyer576_cPlus153Buyer576_cPlus154Buyer576_cPlus155Buyer576_cPlus156Buyer576_cPlus157Buyer576_cPlus158Buyer576_cPlus159Buyer576_cPlus160Buyer576_cPlus161Buyer576_cPlus162Buyer576_cPlus163Buyer576_cPlus164Buyer576_cPlus165Buyer576_cPlus166Buyer576_cPlus167Buyer576_cPlus168Buyer576_cPlus169Buyer576_cPlus170Buyer576_cPlus171Buyer576_cPlus172Buyer576_cPlus173Buyer576_cPlus174Buyer576_cPlus175Buyer576_cPlus176Buyer576_cPlus177Buyer576_cPlus178Buyer576_cPlus179Buyer576_cPlus180Buyer576_cPlus181Buyer576_cPlus182Buyer576_cPlus183Buyer576_cPlus184Buyer576_cPlus185Buyer576_cPlus186Buyer576_cPlus187Buyer576_cPlus188Buyer576_cPlus189Buyer576_cPlus190Buyer576_cPlus191Buyer576_cPlus192Buyer576_cPlus193Buyer576_cPlus194Buyer576_cPlus195Buyer576_cPlus196Buyer576_cPlus197Buyer576_cPlus198Buyer576_cPlus199Buyer576_cPlus200Buyer576_cPlus201Buyer576_cPlus202Buyer576_cPlus203Buyer576_cPlus204Buyer576_cPlus205Buyer576_cPlus206Buyer576_cPlus207Buyer576_cPlus208Buyer576_cPlus209Buyer576_cPlus210Buyer576_cPlus211Buyer576_cPlus212Buyer576_cPlus213Buyer576_cPlus214Buyer576_cPlus215Buyer576_cPlus216Buyer576_cPlus217Buyer576_cPlus218Buyer576_cPlus219Buyer576_cPlus220Buyer576_cPlus221Buyer576_cPlus222Buyer576_cPlus223Buyer576_cPlus224Buyer576_cPlus225Buyer576_cPlus226Buyer576_cPlus227Buyer576_cPlus228Buyer576_cPlus229Buyer576_cPlus230Buyer576_cPlus231Buyer576_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueWitnessExistsOwnOnePriceDiscountedIffCPlus231B576SigRecovery
