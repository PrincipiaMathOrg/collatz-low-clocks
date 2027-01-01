import Collatz.Community.Ledger.CGPaidClassPriceUnique
import Collatz.Community.Ledger.CGPaidClassExclusion

/-! Two-iff collapse on the six Merged Paid classes for the
conditional discount test (notes n-2d3dd0019b, n-43c0fecfba).
`CGPaidClassExclusion` shows the existential unpaid-row witness
over rows C-G is false outright on each Paid class, and
`CGWitnessQuotientUnique.two_iff_of_sevenRow_of_quotientUnique`
gives, under quotient uniqueness at the helper, the two iff
statements restricted to the seven rows.  Combining them: under
quotient (equivalently pick or witness-owner) uniqueness at a
Paid-class helper, strict Batch price comparison, `Discounted`,
and the unpaid-row witness are equivalent and in fact all three
are false.  Also recorded is the pick-level form of the
uniqueness-iff-not-cheaper statements of
`CGPaidClassPriceUnique`.  Whether uniqueness itself holds at
any of these helpers, the necessity projection over all 71
forms, and the unconditional full two iff statements remain
open; no claim that an unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGPaidClassTwoIff
open Row314BatchPointed (Discounted weight)
open CGTerminalWitnessUnique (WitnessOwnerUnique)
open CGWitnessPickUnique (PickUnique)
open CGWitnessQuotientUnique (QuotientUnique)


/-- On the Paid class C, pick uniqueness at the helper
is exactly it not being strictly cheaper than its buyer. -/
theorem pickUnique_C_paidClass_iff_not_cheaper (z : ℕ) :
    PickUnique (CGRowArithmetic.cC (195 + 512 * z)) ↔
      ¬ weight (CGRowArithmetic.cC (195 + 512 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wC (195 + 512 * z))) :=
  CGWitnessQuotientUnique.quotientUnique_iff_pickUnique.symm.trans
    (CGPaidClassPriceUnique.quotientUnique_C_paidClass_iff_not_cheaper z)

/-- Under quotient uniqueness at a Paid-class C helper, the
two iff statements hold there and all three sides are false:
not strictly cheaper than the buyer, not `Discounted`, and no
unpaid-row witness over rows C-G. -/
theorem two_iff_C_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cC (195 + 512 * z))) :
    (weight (CGRowArithmetic.cC (195 + 512 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wC (195 + 512 * z))) ↔
      Discounted (CGRowArithmetic.cC (195 + 512 * z))) ∧
    (Discounted (CGRowArithmetic.cC (195 + 512 * z)) ↔
      CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cC (195 + 512 * z))
        (CGRowArithmetic.wC (195 + 512 * z))) ∧
    (weight (CGRowArithmetic.cC (195 + 512 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wC (195 + 512 * z))) ↔
      CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cC (195 + 512 * z))
        (CGRowArithmetic.wC (195 + 512 * z))) ∧
    ¬ weight (CGRowArithmetic.cC (195 + 512 * z)) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wC (195 + 512 * z))) ∧
    ¬ Discounted (CGRowArithmetic.cC (195 + 512 * z)) ∧
    ¬ CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cC (195 + 512 * z))
      (CGRowArithmetic.wC (195 + 512 * z)) := by
  have hit : CGSevenRowPriceIff.SevenRow (CGRowArithmetic.cC (195 + 512 * z))
      (CGRowArithmetic.wC (195 + 512 * z)) := Or.inr (Or.inr (Or.inl ⟨195 + 512 * z, rfl, rfl⟩))
  have two :=
    CGWitnessQuotientUnique.two_iff_of_sevenRow_of_quotientUnique quot hit
  exact ⟨two.1, two.2.1, two.2.2,
    (CGPaidClassPriceUnique.quotientUnique_C_paidClass_iff_not_cheaper
      z).1 quot,
    CGPaidClassExclusion.not_discounted_C_paidClass_of_quotientUnique
      z quot,
    CGPaidClassExclusion.not_unpaidRow_C_paidClass z⟩


/-- On the Paid class D, pick uniqueness at the helper
is exactly it not being strictly cheaper than its buyer. -/
theorem pickUnique_D_paidClass_iff_not_cheaper (z : ℕ) :
    PickUnique (CGRowArithmetic.cD (291966710 + 536870912 * z)) ↔
      ¬ weight (CGRowArithmetic.cD (291966710 + 536870912 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wD (291966710 + 536870912 * z))) :=
  CGWitnessQuotientUnique.quotientUnique_iff_pickUnique.symm.trans
    (CGPaidClassPriceUnique.quotientUnique_D_paidClass_iff_not_cheaper z)

/-- Under quotient uniqueness at a Paid-class D helper, the
two iff statements hold there and all three sides are false:
not strictly cheaper than the buyer, not `Discounted`, and no
unpaid-row witness over rows C-G. -/
theorem two_iff_D_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cD (291966710 + 536870912 * z))) :
    (weight (CGRowArithmetic.cD (291966710 + 536870912 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wD (291966710 + 536870912 * z))) ↔
      Discounted (CGRowArithmetic.cD (291966710 + 536870912 * z))) ∧
    (Discounted (CGRowArithmetic.cD (291966710 + 536870912 * z)) ↔
      CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cD (291966710 + 536870912 * z))
        (CGRowArithmetic.wD (291966710 + 536870912 * z))) ∧
    (weight (CGRowArithmetic.cD (291966710 + 536870912 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wD (291966710 + 536870912 * z))) ↔
      CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cD (291966710 + 536870912 * z))
        (CGRowArithmetic.wD (291966710 + 536870912 * z))) ∧
    ¬ weight (CGRowArithmetic.cD (291966710 + 536870912 * z)) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wD (291966710 + 536870912 * z))) ∧
    ¬ Discounted (CGRowArithmetic.cD (291966710 + 536870912 * z)) ∧
    ¬ CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cD (291966710 + 536870912 * z))
      (CGRowArithmetic.wD (291966710 + 536870912 * z)) := by
  have hit : CGSevenRowPriceIff.SevenRow (CGRowArithmetic.cD (291966710 + 536870912 * z))
      (CGRowArithmetic.wD (291966710 + 536870912 * z)) := Or.inr (Or.inr (Or.inr (Or.inl ⟨291966710 + 536870912 * z, rfl, rfl⟩)))
  have two :=
    CGWitnessQuotientUnique.two_iff_of_sevenRow_of_quotientUnique quot hit
  exact ⟨two.1, two.2.1, two.2.2,
    (CGPaidClassPriceUnique.quotientUnique_D_paidClass_iff_not_cheaper
      z).1 quot,
    CGPaidClassExclusion.not_discounted_D_paidClass_of_quotientUnique
      z quot,
    CGPaidClassExclusion.not_unpaidRow_D_paidClass z⟩


/-- On the Paid class E, pick uniqueness at the helper
is exactly it not being strictly cheaper than its buyer. -/
theorem pickUnique_E_paidClass_iff_not_cheaper (z : ℕ) :
    PickUnique (CGRowArithmetic.cE (2292411 + 8388608 * z)) ↔
      ¬ weight (CGRowArithmetic.cE (2292411 + 8388608 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wE (2292411 + 8388608 * z))) :=
  CGWitnessQuotientUnique.quotientUnique_iff_pickUnique.symm.trans
    (CGPaidClassPriceUnique.quotientUnique_E_paidClass_iff_not_cheaper z)

/-- Under quotient uniqueness at a Paid-class E helper, the
two iff statements hold there and all three sides are false:
not strictly cheaper than the buyer, not `Discounted`, and no
unpaid-row witness over rows C-G. -/
theorem two_iff_E_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cE (2292411 + 8388608 * z))) :
    (weight (CGRowArithmetic.cE (2292411 + 8388608 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wE (2292411 + 8388608 * z))) ↔
      Discounted (CGRowArithmetic.cE (2292411 + 8388608 * z))) ∧
    (Discounted (CGRowArithmetic.cE (2292411 + 8388608 * z)) ↔
      CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cE (2292411 + 8388608 * z))
        (CGRowArithmetic.wE (2292411 + 8388608 * z))) ∧
    (weight (CGRowArithmetic.cE (2292411 + 8388608 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wE (2292411 + 8388608 * z))) ↔
      CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cE (2292411 + 8388608 * z))
        (CGRowArithmetic.wE (2292411 + 8388608 * z))) ∧
    ¬ weight (CGRowArithmetic.cE (2292411 + 8388608 * z)) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wE (2292411 + 8388608 * z))) ∧
    ¬ Discounted (CGRowArithmetic.cE (2292411 + 8388608 * z)) ∧
    ¬ CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cE (2292411 + 8388608 * z))
      (CGRowArithmetic.wE (2292411 + 8388608 * z)) := by
  have hit : CGSevenRowPriceIff.SevenRow (CGRowArithmetic.cE (2292411 + 8388608 * z))
      (CGRowArithmetic.wE (2292411 + 8388608 * z)) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2292411 + 8388608 * z, rfl, rfl⟩))))
  have two :=
    CGWitnessQuotientUnique.two_iff_of_sevenRow_of_quotientUnique quot hit
  exact ⟨two.1, two.2.1, two.2.2,
    (CGPaidClassPriceUnique.quotientUnique_E_paidClass_iff_not_cheaper
      z).1 quot,
    CGPaidClassExclusion.not_discounted_E_paidClass_of_quotientUnique
      z quot,
    CGPaidClassExclusion.not_unpaidRow_E_paidClass z⟩


/-- On the Paid class F, pick uniqueness at the helper
is exactly it not being strictly cheaper than its buyer. -/
theorem pickUnique_F_paidClass_iff_not_cheaper (z : ℕ) :
    PickUnique (CGRowArithmetic.cF (7884817 + 8388608 * z)) ↔
      ¬ weight (CGRowArithmetic.cF (7884817 + 8388608 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wF (7884817 + 8388608 * z))) :=
  CGWitnessQuotientUnique.quotientUnique_iff_pickUnique.symm.trans
    (CGPaidClassPriceUnique.quotientUnique_F_paidClass_iff_not_cheaper z)

/-- Under quotient uniqueness at a Paid-class F helper, the
two iff statements hold there and all three sides are false:
not strictly cheaper than the buyer, not `Discounted`, and no
unpaid-row witness over rows C-G. -/
theorem two_iff_F_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cF (7884817 + 8388608 * z))) :
    (weight (CGRowArithmetic.cF (7884817 + 8388608 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wF (7884817 + 8388608 * z))) ↔
      Discounted (CGRowArithmetic.cF (7884817 + 8388608 * z))) ∧
    (Discounted (CGRowArithmetic.cF (7884817 + 8388608 * z)) ↔
      CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cF (7884817 + 8388608 * z))
        (CGRowArithmetic.wF (7884817 + 8388608 * z))) ∧
    (weight (CGRowArithmetic.cF (7884817 + 8388608 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wF (7884817 + 8388608 * z))) ↔
      CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cF (7884817 + 8388608 * z))
        (CGRowArithmetic.wF (7884817 + 8388608 * z))) ∧
    ¬ weight (CGRowArithmetic.cF (7884817 + 8388608 * z)) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wF (7884817 + 8388608 * z))) ∧
    ¬ Discounted (CGRowArithmetic.cF (7884817 + 8388608 * z)) ∧
    ¬ CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cF (7884817 + 8388608 * z))
      (CGRowArithmetic.wF (7884817 + 8388608 * z)) := by
  have hit : CGSevenRowPriceIff.SevenRow (CGRowArithmetic.cF (7884817 + 8388608 * z))
      (CGRowArithmetic.wF (7884817 + 8388608 * z)) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨7884817 + 8388608 * z, rfl, rfl⟩)))))
  have two :=
    CGWitnessQuotientUnique.two_iff_of_sevenRow_of_quotientUnique quot hit
  exact ⟨two.1, two.2.1, two.2.2,
    (CGPaidClassPriceUnique.quotientUnique_F_paidClass_iff_not_cheaper
      z).1 quot,
    CGPaidClassExclusion.not_discounted_F_paidClass_of_quotientUnique
      z quot,
    CGPaidClassExclusion.not_unpaidRow_F_paidClass z⟩


/-- On the Paid class G1, pick uniqueness at the helper
is exactly it not being strictly cheaper than its buyer. -/
theorem pickUnique_G1_paidClass_iff_not_cheaper (z : ℕ) :
    PickUnique (CGRowArithmetic.cG (10089 + 32768 * z)) ↔
      ¬ weight (CGRowArithmetic.cG (10089 + 32768 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wG (10089 + 32768 * z))) :=
  CGWitnessQuotientUnique.quotientUnique_iff_pickUnique.symm.trans
    (CGPaidClassPriceUnique.quotientUnique_G1_paidClass_iff_not_cheaper z)

/-- Under quotient uniqueness at a Paid-class G1 helper, the
two iff statements hold there and all three sides are false:
not strictly cheaper than the buyer, not `Discounted`, and no
unpaid-row witness over rows C-G. -/
theorem two_iff_G1_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cG (10089 + 32768 * z))) :
    (weight (CGRowArithmetic.cG (10089 + 32768 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wG (10089 + 32768 * z))) ↔
      Discounted (CGRowArithmetic.cG (10089 + 32768 * z))) ∧
    (Discounted (CGRowArithmetic.cG (10089 + 32768 * z)) ↔
      CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cG (10089 + 32768 * z))
        (CGRowArithmetic.wG (10089 + 32768 * z))) ∧
    (weight (CGRowArithmetic.cG (10089 + 32768 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wG (10089 + 32768 * z))) ↔
      CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cG (10089 + 32768 * z))
        (CGRowArithmetic.wG (10089 + 32768 * z))) ∧
    ¬ weight (CGRowArithmetic.cG (10089 + 32768 * z)) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wG (10089 + 32768 * z))) ∧
    ¬ Discounted (CGRowArithmetic.cG (10089 + 32768 * z)) ∧
    ¬ CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cG (10089 + 32768 * z))
      (CGRowArithmetic.wG (10089 + 32768 * z)) := by
  have hit : CGSevenRowPriceIff.SevenRow (CGRowArithmetic.cG (10089 + 32768 * z))
      (CGRowArithmetic.wG (10089 + 32768 * z)) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨10089 + 32768 * z, rfl, rfl⟩)))))
  have two :=
    CGWitnessQuotientUnique.two_iff_of_sevenRow_of_quotientUnique quot hit
  exact ⟨two.1, two.2.1, two.2.2,
    (CGPaidClassPriceUnique.quotientUnique_G1_paidClass_iff_not_cheaper
      z).1 quot,
    CGPaidClassExclusion.not_discounted_G1_paidClass_of_quotientUnique
      z quot,
    CGPaidClassExclusion.not_unpaidRow_G1_paidClass z⟩


/-- On the Paid class G2, pick uniqueness at the helper
is exactly it not being strictly cheaper than its buyer. -/
theorem pickUnique_G2_paidClass_iff_not_cheaper (z : ℕ) :
    PickUnique (CGRowArithmetic.cG (17833 + 32768 * z)) ↔
      ¬ weight (CGRowArithmetic.cG (17833 + 32768 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wG (17833 + 32768 * z))) :=
  CGWitnessQuotientUnique.quotientUnique_iff_pickUnique.symm.trans
    (CGPaidClassPriceUnique.quotientUnique_G2_paidClass_iff_not_cheaper z)

/-- Under quotient uniqueness at a Paid-class G2 helper, the
two iff statements hold there and all three sides are false:
not strictly cheaper than the buyer, not `Discounted`, and no
unpaid-row witness over rows C-G. -/
theorem two_iff_G2_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cG (17833 + 32768 * z))) :
    (weight (CGRowArithmetic.cG (17833 + 32768 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wG (17833 + 32768 * z))) ↔
      Discounted (CGRowArithmetic.cG (17833 + 32768 * z))) ∧
    (Discounted (CGRowArithmetic.cG (17833 + 32768 * z)) ↔
      CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cG (17833 + 32768 * z))
        (CGRowArithmetic.wG (17833 + 32768 * z))) ∧
    (weight (CGRowArithmetic.cG (17833 + 32768 * z)) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wG (17833 + 32768 * z))) ↔
      CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cG (17833 + 32768 * z))
        (CGRowArithmetic.wG (17833 + 32768 * z))) ∧
    ¬ weight (CGRowArithmetic.cG (17833 + 32768 * z)) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wG (17833 + 32768 * z))) ∧
    ¬ Discounted (CGRowArithmetic.cG (17833 + 32768 * z)) ∧
    ¬ CGWitnessSufficiency.UnpaidRow (CGRowArithmetic.cG (17833 + 32768 * z))
      (CGRowArithmetic.wG (17833 + 32768 * z)) := by
  have hit : CGSevenRowPriceIff.SevenRow (CGRowArithmetic.cG (17833 + 32768 * z))
      (CGRowArithmetic.wG (17833 + 32768 * z)) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨17833 + 32768 * z, rfl, rfl⟩)))))
  have two :=
    CGWitnessQuotientUnique.two_iff_of_sevenRow_of_quotientUnique quot hit
  exact ⟨two.1, two.2.1, two.2.2,
    (CGPaidClassPriceUnique.quotientUnique_G2_paidClass_iff_not_cheaper
      z).1 quot,
    CGPaidClassExclusion.not_discounted_G2_paidClass_of_quotientUnique
      z quot,
    CGPaidClassExclusion.not_unpaidRow_G2_paidClass z⟩


#print axioms pickUnique_C_paidClass_iff_not_cheaper
#print axioms two_iff_C_paidClass_of_quotientUnique
#print axioms two_iff_G2_paidClass_of_quotientUnique

end CollatzConjecture.CGPaidClassTwoIff
