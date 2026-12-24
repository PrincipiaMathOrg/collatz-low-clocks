import Collatz.Community.Ledger.CGABOwnOneTwoIff

/-! Collapsed-class assembly for the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba).  The collapsed classes are
rows A/B together with the six Merged Paid classes on rows C-G:
exactly the seven-row helpers where the unpaid-row witness is
false outright and quotient uniqueness collapses to
not-`Discounted`, equivalently not strictly cheaper than the
buyer.  On a collapsed class the second iff statement
(`Discounted` iff unpaid-row witness) is therefore itself
equivalent to quotient uniqueness, and under quotient uniqueness
both iff statements hold with all three sides false.  Whether
quotient uniqueness holds on any collapsed class, the necessity
projection over all 71 forms, and the unconditional full two iff
statements remain open; no claim that an unpaid-row witness is
satisfiable. -/
namespace CollatzConjecture.CGCollapsedClassTwoIff
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)

/-- A collapsed class: row A, row B, or one of the six Merged
Paid classes on rows C-G, with matching buyer parameter. -/
def CollapsedClass (c w : ℕ) : Prop :=
    (∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t) ∨
    (∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t) ∨
    (∃ t, c = CGRowArithmetic.cC (195 + 512 * t) ∧ w = CGRowArithmetic.wC (195 + 512 * t)) ∨
    (∃ t, c = CGRowArithmetic.cD (291966710 + 536870912 * t) ∧ w = CGRowArithmetic.wD (291966710 + 536870912 * t)) ∨
    (∃ t, c = CGRowArithmetic.cE (2292411 + 8388608 * t) ∧ w = CGRowArithmetic.wE (2292411 + 8388608 * t)) ∨
    (∃ t, c = CGRowArithmetic.cF (7884817 + 8388608 * t) ∧ w = CGRowArithmetic.wF (7884817 + 8388608 * t)) ∨
    (∃ t, c = CGRowArithmetic.cG (10089 + 32768 * t) ∧ w = CGRowArithmetic.wG (10089 + 32768 * t)) ∨
    ∃ t, c = CGRowArithmetic.cG (17833 + 32768 * t) ∧ w = CGRowArithmetic.wG (17833 + 32768 * t)

/-- Every collapsed class is a seven-row helper. -/
theorem sevenRow_of_collapsedClass {c w : ℕ}
    (hit : CollapsedClass c w) :
    CGSevenRowPriceIff.SevenRow c w := by
  rcases hit with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · exact Or.inl ⟨t, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨t, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨195 + 512 * t, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨291966710 + 536870912 * t, rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2292411 + 8388608 * t, rfl, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨7884817 + 8388608 * t, rfl, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨10089 + 32768 * t, rfl, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨17833 + 32768 * t, rfl, rfl⟩)))))

/-- The unpaid-row witness is false outright on every collapsed
class. -/
theorem not_unpaidRow_of_collapsedClass {c w : ℕ}
    (hit : CollapsedClass c w) :
    ¬ CGWitnessSufficiency.UnpaidRow c w := by
  rcases hit with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · exact CGSevenRowWitness.not_unpaidRow_of_w_mod_A (CGSevenRowWitness.wA_mod t)
  · exact CGSevenRowWitness.not_unpaidRow_of_w_mod_B (CGSevenRowWitness.wB_mod t)
  · exact CGPaidClassExclusion.not_unpaidRow_C_paidClass t
  · exact CGPaidClassExclusion.not_unpaidRow_D_paidClass t
  · exact CGPaidClassExclusion.not_unpaidRow_E_paidClass t
  · exact CGPaidClassExclusion.not_unpaidRow_F_paidClass t
  · exact CGPaidClassExclusion.not_unpaidRow_G1_paidClass t
  · exact CGPaidClassExclusion.not_unpaidRow_G2_paidClass t

/-- On a collapsed class, quotient uniqueness is exactly
not-`Discounted`. -/
theorem quotientUnique_iff_not_discounted_of_collapsedClass
    {c w : ℕ} (hit : CollapsedClass c w) :
    QuotientUnique c ↔ ¬ Discounted c := by
  rcases hit with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · exact CGABOwnOneTwoIff.quotientUnique_A_iff_not_discounted t
  · exact CGABOwnOneTwoIff.quotientUnique_B_iff_not_discounted t
  · exact CGPaidClassUnique.quotientUnique_C_paidClass_iff_not_discounted t
  · exact CGPaidClassUnique.quotientUnique_D_paidClass_iff_not_discounted t
  · exact CGPaidClassUnique.quotientUnique_E_paidClass_iff_not_discounted t
  · exact CGPaidClassUnique.quotientUnique_F_paidClass_iff_not_discounted t
  · exact CGPaidClassUnique.quotientUnique_G1_paidClass_iff_not_discounted t
  · exact CGPaidClassUnique.quotientUnique_G2_paidClass_iff_not_discounted t

/-- On a collapsed class, quotient uniqueness is exactly the
helper not being strictly cheaper than its buyer. -/
theorem quotientUnique_iff_not_cheaper_of_collapsedClass
    {c w : ℕ} (hit : CollapsedClass c w) :
    QuotientUnique c ↔
      ¬ weight c < weight (CGRowArithmetic.buyer w) := by
  rcases hit with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · exact CGABOwnOneTwoIff.quotientUnique_A_iff_not_cheaper t
  · exact CGABOwnOneTwoIff.quotientUnique_B_iff_not_cheaper t
  · exact CGPaidClassPriceUnique.quotientUnique_C_paidClass_iff_not_cheaper t
  · exact CGPaidClassPriceUnique.quotientUnique_D_paidClass_iff_not_cheaper t
  · exact CGPaidClassPriceUnique.quotientUnique_E_paidClass_iff_not_cheaper t
  · exact CGPaidClassPriceUnique.quotientUnique_F_paidClass_iff_not_cheaper t
  · exact CGPaidClassPriceUnique.quotientUnique_G1_paidClass_iff_not_cheaper t
  · exact CGPaidClassPriceUnique.quotientUnique_G2_paidClass_iff_not_cheaper t

/-- On a collapsed class, the second iff statement is itself
equivalent to quotient uniqueness: the unpaid-row side is false,
so it holds exactly when the helper is not `Discounted`. -/
theorem discounted_iff_unpaidRow_iff_quotientUnique_of_collapsedClass
    {c w : ℕ} (hit : CollapsedClass c w) :
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ↔
      QuotientUnique c := by
  have nunpaid := not_unpaidRow_of_collapsedClass hit
  have hquot :=
    quotientUnique_iff_not_discounted_of_collapsedClass hit
  constructor
  · intro hiff
    exact hquot.2 (fun disc => nunpaid (hiff.1 disc))
  · intro quot
    have ndisc := hquot.1 quot
    exact ⟨fun disc => absurd disc ndisc,
      fun unpaid => absurd unpaid nunpaid⟩

/-- The price iff statement holds unconditionally on a collapsed
class, being a seven-row helper. -/
theorem price_iff_of_collapsedClass {c w : ℕ}
    (hit : CollapsedClass c w) :
    weight c < weight (CGRowArithmetic.buyer w) ↔ Discounted c :=
  CGSevenRowPriceIff.price_iff_of_sevenRow
    (sevenRow_of_collapsedClass hit)

/-- Under quotient uniqueness on a collapsed class, both iff
statements hold and all three sides are false. -/
theorem two_iff_of_collapsedClass_of_quotientUnique
    {c w : ℕ} (hit : CollapsedClass c w)
    (quot : QuotientUnique c) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔
      Discounted c) ∧
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
    (weight c < weight (CGRowArithmetic.buyer w) ↔
      CGWitnessSufficiency.UnpaidRow c w) ∧
    ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
    ¬ Discounted c ∧
    ¬ CGWitnessSufficiency.UnpaidRow c w := by
  rcases hit with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · exact CGABOwnOneTwoIff.two_iff_A_of_quotientUnique t quot
  · exact CGABOwnOneTwoIff.two_iff_B_of_quotientUnique t quot
  · exact CGPaidClassTwoIff.two_iff_C_paidClass_of_quotientUnique t quot
  · exact CGPaidClassTwoIff.two_iff_D_paidClass_of_quotientUnique t quot
  · exact CGPaidClassTwoIff.two_iff_E_paidClass_of_quotientUnique t quot
  · exact CGPaidClassTwoIff.two_iff_F_paidClass_of_quotientUnique t quot
  · exact CGPaidClassTwoIff.two_iff_G1_paidClass_of_quotientUnique t quot
  · exact CGPaidClassTwoIff.two_iff_G2_paidClass_of_quotientUnique t quot

#print axioms sevenRow_of_collapsedClass
#print axioms not_unpaidRow_of_collapsedClass
#print axioms quotientUnique_iff_not_discounted_of_collapsedClass
#print axioms quotientUnique_iff_not_cheaper_of_collapsedClass
#print axioms discounted_iff_unpaidRow_iff_quotientUnique_of_collapsedClass
#print axioms price_iff_of_collapsedClass
#print axioms two_iff_of_collapsedClass_of_quotientUnique

end CollatzConjecture.CGCollapsedClassTwoIff
