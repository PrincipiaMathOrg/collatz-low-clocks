import Collatz.Community.Ledger.CGPaidClassUnique
import Collatz.Community.Ledger.CGSevenRowPriceIff

/-! Price form of uniqueness at Paid-class helpers for the
conditional discount test (notes n-2d3dd0019b, n-43c0fecfba).
`CGPaidClassUnique` gives, on each of the six Merged Paid classes
of rows C-G, quotient/witness-owner uniqueness at the helper
exactly when it is not Discounted; the row price iff
(`CGPriceIff.price_iff_C/D/E/F/G`) identifies Discounted with
strictly cheaper than the buyer at the Batch weight. Hence on
those classes uniqueness is exactly not-strictly-cheaper, the
converse of the one-direction exclusion in
`CGPaidClassExclusion`. On rows A/B only the forward direction
is recorded (uniqueness implies not cheaper); the converse
would need OwnOne on A/B, which is not asserted. Whether
uniqueness holds at any of these helpers, the necessity
projection over all 71 forms, and the unconditional full two
iff statements remain open; no claim that an unpaid-row witness
is satisfiable. -/
namespace CollatzConjecture.CGPaidClassPriceUnique
open Row314BatchPointed (weight)
open CGTerminalWitnessUnique (WitnessOwnerUnique)
open CGWitnessQuotientUnique (QuotientUnique)


/-- On the Paid class C, quotient uniqueness at the helper
is exactly it not being strictly cheaper than its buyer. -/
theorem quotientUnique_C_paidClass_iff_not_cheaper (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cC (195 + 512 * z)) ↔
      ¬ weight (CGRowArithmetic.cC (195 + 512 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wC (195 + 512 * z))) :=
  (CGPaidClassUnique.quotientUnique_C_paidClass_iff_not_discounted z).trans
    (not_congr (CGPriceIff.price_iff_C _)).symm

/-- On the Paid class C, witness-owner uniqueness at the
helper is exactly it not being strictly cheaper than its buyer. -/
theorem witnessOwnerUnique_C_paidClass_iff_not_cheaper (z : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cC (195 + 512 * z)) ↔
      ¬ weight (CGRowArithmetic.cC (195 + 512 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wC (195 + 512 * z))) :=
  CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.trans
    (quotientUnique_C_paidClass_iff_not_cheaper z)


/-- On the Paid class D, quotient uniqueness at the helper
is exactly it not being strictly cheaper than its buyer. -/
theorem quotientUnique_D_paidClass_iff_not_cheaper (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cD (291966710 + 536870912 * z)) ↔
      ¬ weight (CGRowArithmetic.cD (291966710 + 536870912 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wD (291966710 + 536870912 * z))) :=
  (CGPaidClassUnique.quotientUnique_D_paidClass_iff_not_discounted z).trans
    (not_congr (CGPriceIff.price_iff_D _)).symm

/-- On the Paid class D, witness-owner uniqueness at the
helper is exactly it not being strictly cheaper than its buyer. -/
theorem witnessOwnerUnique_D_paidClass_iff_not_cheaper (z : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cD (291966710 + 536870912 * z)) ↔
      ¬ weight (CGRowArithmetic.cD (291966710 + 536870912 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wD (291966710 + 536870912 * z))) :=
  CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.trans
    (quotientUnique_D_paidClass_iff_not_cheaper z)


/-- On the Paid class E, quotient uniqueness at the helper
is exactly it not being strictly cheaper than its buyer. -/
theorem quotientUnique_E_paidClass_iff_not_cheaper (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cE (2292411 + 8388608 * z)) ↔
      ¬ weight (CGRowArithmetic.cE (2292411 + 8388608 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wE (2292411 + 8388608 * z))) :=
  (CGPaidClassUnique.quotientUnique_E_paidClass_iff_not_discounted z).trans
    (not_congr (CGPriceIff.price_iff_E _)).symm

/-- On the Paid class E, witness-owner uniqueness at the
helper is exactly it not being strictly cheaper than its buyer. -/
theorem witnessOwnerUnique_E_paidClass_iff_not_cheaper (z : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cE (2292411 + 8388608 * z)) ↔
      ¬ weight (CGRowArithmetic.cE (2292411 + 8388608 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wE (2292411 + 8388608 * z))) :=
  CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.trans
    (quotientUnique_E_paidClass_iff_not_cheaper z)


/-- On the Paid class F, quotient uniqueness at the helper
is exactly it not being strictly cheaper than its buyer. -/
theorem quotientUnique_F_paidClass_iff_not_cheaper (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cF (7884817 + 8388608 * z)) ↔
      ¬ weight (CGRowArithmetic.cF (7884817 + 8388608 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wF (7884817 + 8388608 * z))) :=
  (CGPaidClassUnique.quotientUnique_F_paidClass_iff_not_discounted z).trans
    (not_congr (CGPriceIff.price_iff_F _)).symm

/-- On the Paid class F, witness-owner uniqueness at the
helper is exactly it not being strictly cheaper than its buyer. -/
theorem witnessOwnerUnique_F_paidClass_iff_not_cheaper (z : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cF (7884817 + 8388608 * z)) ↔
      ¬ weight (CGRowArithmetic.cF (7884817 + 8388608 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wF (7884817 + 8388608 * z))) :=
  CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.trans
    (quotientUnique_F_paidClass_iff_not_cheaper z)


/-- On the Paid class G1, quotient uniqueness at the helper
is exactly it not being strictly cheaper than its buyer. -/
theorem quotientUnique_G1_paidClass_iff_not_cheaper (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cG (10089 + 32768 * z)) ↔
      ¬ weight (CGRowArithmetic.cG (10089 + 32768 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wG (10089 + 32768 * z))) :=
  (CGPaidClassUnique.quotientUnique_G1_paidClass_iff_not_discounted z).trans
    (not_congr (CGPriceIff.price_iff_G _)).symm

/-- On the Paid class G1, witness-owner uniqueness at the
helper is exactly it not being strictly cheaper than its buyer. -/
theorem witnessOwnerUnique_G1_paidClass_iff_not_cheaper (z : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cG (10089 + 32768 * z)) ↔
      ¬ weight (CGRowArithmetic.cG (10089 + 32768 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wG (10089 + 32768 * z))) :=
  CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.trans
    (quotientUnique_G1_paidClass_iff_not_cheaper z)


/-- On the Paid class G2, quotient uniqueness at the helper
is exactly it not being strictly cheaper than its buyer. -/
theorem quotientUnique_G2_paidClass_iff_not_cheaper (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cG (17833 + 32768 * z)) ↔
      ¬ weight (CGRowArithmetic.cG (17833 + 32768 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wG (17833 + 32768 * z))) :=
  (CGPaidClassUnique.quotientUnique_G2_paidClass_iff_not_discounted z).trans
    (not_congr (CGPriceIff.price_iff_G _)).symm

/-- On the Paid class G2, witness-owner uniqueness at the
helper is exactly it not being strictly cheaper than its buyer. -/
theorem witnessOwnerUnique_G2_paidClass_iff_not_cheaper (z : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cG (17833 + 32768 * z)) ↔
      ¬ weight (CGRowArithmetic.cG (17833 + 32768 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wG (17833 + 32768 * z))) :=
  CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.trans
    (quotientUnique_G2_paidClass_iff_not_cheaper z)


/-- Under quotient uniqueness at `cA t`, it is not strictly
cheaper than its buyer at the Batch weight. -/
theorem not_cheaper_cA_of_quotientUnique (t : ℕ)
    (quot : QuotientUnique (CGSixRowPriceIff.cA t)) :
    ¬ weight (CGSixRowPriceIff.cA t) <
      weight (CGRowArithmetic.buyer (CGSixRowPriceIff.wA t)) :=
  fun cheap =>
    CGWitnessQuotientUnique.not_discounted_cA_of_quotientUnique t quot
      ((CGSevenRowPriceIff.price_iff_A t).1 cheap)


/-- Under quotient uniqueness at `cB t`, it is not strictly
cheaper than its buyer at the Batch weight. -/
theorem not_cheaper_cB_of_quotientUnique (t : ℕ)
    (quot : QuotientUnique (CGSixRowPriceIff.cB t)) :
    ¬ weight (CGSixRowPriceIff.cB t) <
      weight (CGRowArithmetic.buyer (CGSixRowPriceIff.wB t)) :=
  fun cheap =>
    CGWitnessQuotientUnique.not_discounted_cB_of_quotientUnique t quot
      ((CGSixRowPriceIff.price_iff_B t).1 cheap)


#print axioms quotientUnique_C_paidClass_iff_not_cheaper
#print axioms witnessOwnerUnique_G2_paidClass_iff_not_cheaper
#print axioms not_cheaper_cA_of_quotientUnique

end CollatzConjecture.CGPaidClassPriceUnique
