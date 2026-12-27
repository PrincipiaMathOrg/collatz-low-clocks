import Collatz.Community.Ledger.CGPaidClassExclusion

/-! Uniqueness at Paid-class helpers for the conditional discount
test (notes n-2d3dd0019b, n-43c0fecfba). On each of the six Merged
Paid classes of rows C-G (`CGPaidClassExclusion`), the matching row
owner is Paid at the stock, so the row uniqueness condition
(Paid implies no witness-shaped owner, plus subsingleton) collapses:
`WitnessOwnerUnique`, equivalently `QuotientUnique`, at such a helper
holds exactly when there is no witness-shaped owner at all. Since
`OwnOne` is known on rows C-G and `Discounted` is `OwnOne` plus a
witness-shaped owner, uniqueness at a Paid-class helper is also
exactly not-Discounted there. The same quotient collapse on rows
A/B (whose owners are always Paid) is included. Whether uniqueness
holds at any of these helpers, the necessity projection over all
71 forms, and the unconditional full two iff statements remain
open; no claim that an unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGPaidClassUnique
open Row314BatchPointed (Discounted)
open CGTerminalWitnessUnique (WitnessOwner WitnessOwnerUnique)
open CGWitnessQuotientUnique (QuotientUnique)

/-- On the Paid class C, witness-owner uniqueness at the helper
is exactly there being no witness-shaped owner at all. -/
theorem witnessOwnerUnique_C_paidClass_iff_no_witness (z : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cC (195 + 512 * z)) ↔
      ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cC (195 + 512 * z)) := by
  constructor
  · intro uniq
    exact ((CGWitnessUniqueRows.witnessOwnerUnique_cC_iff _).1
      uniq).1 (CGWholeClassMergers.paid_C _ z)
  · intro none
    exact (CGWitnessUniqueRows.witnessOwnerUnique_cC_iff _).2
      ⟨fun _ => none,
        fun h₁ _ hw₁ _ => absurd hw₁ (none h₁)⟩

/-- On the Paid class C, quotient uniqueness at the helper is
exactly there being no witness-shaped owner at all. -/
theorem quotientUnique_C_paidClass_iff_no_witness (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cC (195 + 512 * z)) ↔
      ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cC (195 + 512 * z)) :=
  CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.symm.trans
    (witnessOwnerUnique_C_paidClass_iff_no_witness z)

/-- On the Paid class C, quotient uniqueness at the helper is
exactly not-Discounted there. -/
theorem quotientUnique_C_paidClass_iff_not_discounted (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cC (195 + 512 * z)) ↔ ¬ Discounted (CGRowArithmetic.cC (195 + 512 * z)) := by
  constructor
  · intro quot disc
    obtain ⟨-, h, hw⟩ :=
      CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.1 disc
    exact (quotientUnique_C_paidClass_iff_no_witness z).1 quot h hw
  · intro ndisc
    refine (quotientUnique_C_paidClass_iff_no_witness z).2
      (fun h hw => ndisc ?_)
    exact CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.2
      ⟨CGResidualArithmetic.own_one_C _, h, hw⟩

/-- On the Paid class D, witness-owner uniqueness at the helper
is exactly there being no witness-shaped owner at all. -/
theorem witnessOwnerUnique_D_paidClass_iff_no_witness (z : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cD (291966710 + 536870912 * z)) ↔
      ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cD (291966710 + 536870912 * z)) := by
  constructor
  · intro uniq
    exact ((CGWitnessUniqueRows.witnessOwnerUnique_cD_iff _).1
      uniq).1 (CGWholeClassMergers.paid_D _ z)
  · intro none
    exact (CGWitnessUniqueRows.witnessOwnerUnique_cD_iff _).2
      ⟨fun _ => none,
        fun h₁ _ hw₁ _ => absurd hw₁ (none h₁)⟩

/-- On the Paid class D, quotient uniqueness at the helper is
exactly there being no witness-shaped owner at all. -/
theorem quotientUnique_D_paidClass_iff_no_witness (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cD (291966710 + 536870912 * z)) ↔
      ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cD (291966710 + 536870912 * z)) :=
  CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.symm.trans
    (witnessOwnerUnique_D_paidClass_iff_no_witness z)

/-- On the Paid class D, quotient uniqueness at the helper is
exactly not-Discounted there. -/
theorem quotientUnique_D_paidClass_iff_not_discounted (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cD (291966710 + 536870912 * z)) ↔ ¬ Discounted (CGRowArithmetic.cD (291966710 + 536870912 * z)) := by
  constructor
  · intro quot disc
    obtain ⟨-, h, hw⟩ :=
      CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.1 disc
    exact (quotientUnique_D_paidClass_iff_no_witness z).1 quot h hw
  · intro ndisc
    refine (quotientUnique_D_paidClass_iff_no_witness z).2
      (fun h hw => ndisc ?_)
    exact CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.2
      ⟨CGResidualArithmetic.own_one_D _, h, hw⟩

/-- On the Paid class E, witness-owner uniqueness at the helper
is exactly there being no witness-shaped owner at all. -/
theorem witnessOwnerUnique_E_paidClass_iff_no_witness (z : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cE (2292411 + 8388608 * z)) ↔
      ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cE (2292411 + 8388608 * z)) := by
  constructor
  · intro uniq
    exact ((CGWitnessUniqueRows.witnessOwnerUnique_cE_iff _).1
      uniq).1 (CGWholeClassMergers.paid_E _ z)
  · intro none
    exact (CGWitnessUniqueRows.witnessOwnerUnique_cE_iff _).2
      ⟨fun _ => none,
        fun h₁ _ hw₁ _ => absurd hw₁ (none h₁)⟩

/-- On the Paid class E, quotient uniqueness at the helper is
exactly there being no witness-shaped owner at all. -/
theorem quotientUnique_E_paidClass_iff_no_witness (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cE (2292411 + 8388608 * z)) ↔
      ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cE (2292411 + 8388608 * z)) :=
  CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.symm.trans
    (witnessOwnerUnique_E_paidClass_iff_no_witness z)

/-- On the Paid class E, quotient uniqueness at the helper is
exactly not-Discounted there. -/
theorem quotientUnique_E_paidClass_iff_not_discounted (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cE (2292411 + 8388608 * z)) ↔ ¬ Discounted (CGRowArithmetic.cE (2292411 + 8388608 * z)) := by
  constructor
  · intro quot disc
    obtain ⟨-, h, hw⟩ :=
      CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.1 disc
    exact (quotientUnique_E_paidClass_iff_no_witness z).1 quot h hw
  · intro ndisc
    refine (quotientUnique_E_paidClass_iff_no_witness z).2
      (fun h hw => ndisc ?_)
    exact CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.2
      ⟨CGResidualArithmetic.own_one_E _, h, hw⟩

/-- On the Paid class F, witness-owner uniqueness at the helper
is exactly there being no witness-shaped owner at all. -/
theorem witnessOwnerUnique_F_paidClass_iff_no_witness (z : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cF (7884817 + 8388608 * z)) ↔
      ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cF (7884817 + 8388608 * z)) := by
  constructor
  · intro uniq
    exact ((CGWitnessUniqueRows.witnessOwnerUnique_cF_iff _).1
      uniq).1 (CGWholeClassMergers.paid_F _ z)
  · intro none
    exact (CGWitnessUniqueRows.witnessOwnerUnique_cF_iff _).2
      ⟨fun _ => none,
        fun h₁ _ hw₁ _ => absurd hw₁ (none h₁)⟩

/-- On the Paid class F, quotient uniqueness at the helper is
exactly there being no witness-shaped owner at all. -/
theorem quotientUnique_F_paidClass_iff_no_witness (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cF (7884817 + 8388608 * z)) ↔
      ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cF (7884817 + 8388608 * z)) :=
  CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.symm.trans
    (witnessOwnerUnique_F_paidClass_iff_no_witness z)

/-- On the Paid class F, quotient uniqueness at the helper is
exactly not-Discounted there. -/
theorem quotientUnique_F_paidClass_iff_not_discounted (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cF (7884817 + 8388608 * z)) ↔ ¬ Discounted (CGRowArithmetic.cF (7884817 + 8388608 * z)) := by
  constructor
  · intro quot disc
    obtain ⟨-, h, hw⟩ :=
      CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.1 disc
    exact (quotientUnique_F_paidClass_iff_no_witness z).1 quot h hw
  · intro ndisc
    refine (quotientUnique_F_paidClass_iff_no_witness z).2
      (fun h hw => ndisc ?_)
    exact CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.2
      ⟨CGResidualArithmetic.own_one_F _, h, hw⟩

/-- On the Paid class G1, witness-owner uniqueness at the helper
is exactly there being no witness-shaped owner at all. -/
theorem witnessOwnerUnique_G1_paidClass_iff_no_witness (z : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cG (10089 + 32768 * z)) ↔
      ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cG (10089 + 32768 * z)) := by
  constructor
  · intro uniq
    exact ((CGWitnessUniqueRows.witnessOwnerUnique_cG_iff _).1
      uniq).1 (CGWholeClassMergers.paid_G1 _ z)
  · intro none
    exact (CGWitnessUniqueRows.witnessOwnerUnique_cG_iff _).2
      ⟨fun _ => none,
        fun h₁ _ hw₁ _ => absurd hw₁ (none h₁)⟩

/-- On the Paid class G1, quotient uniqueness at the helper is
exactly there being no witness-shaped owner at all. -/
theorem quotientUnique_G1_paidClass_iff_no_witness (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cG (10089 + 32768 * z)) ↔
      ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cG (10089 + 32768 * z)) :=
  CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.symm.trans
    (witnessOwnerUnique_G1_paidClass_iff_no_witness z)

/-- On the Paid class G1, quotient uniqueness at the helper is
exactly not-Discounted there. -/
theorem quotientUnique_G1_paidClass_iff_not_discounted (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cG (10089 + 32768 * z)) ↔ ¬ Discounted (CGRowArithmetic.cG (10089 + 32768 * z)) := by
  constructor
  · intro quot disc
    obtain ⟨-, h, hw⟩ :=
      CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.1 disc
    exact (quotientUnique_G1_paidClass_iff_no_witness z).1 quot h hw
  · intro ndisc
    refine (quotientUnique_G1_paidClass_iff_no_witness z).2
      (fun h hw => ndisc ?_)
    exact CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.2
      ⟨CGResidualArithmetic.own_one_G _, h, hw⟩

/-- On the Paid class G2, witness-owner uniqueness at the helper
is exactly there being no witness-shaped owner at all. -/
theorem witnessOwnerUnique_G2_paidClass_iff_no_witness (z : ℕ) :
    WitnessOwnerUnique (CGRowArithmetic.cG (17833 + 32768 * z)) ↔
      ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cG (17833 + 32768 * z)) := by
  constructor
  · intro uniq
    exact ((CGWitnessUniqueRows.witnessOwnerUnique_cG_iff _).1
      uniq).1 (CGWholeClassMergers.paid_G2 _ z)
  · intro none
    exact (CGWitnessUniqueRows.witnessOwnerUnique_cG_iff _).2
      ⟨fun _ => none,
        fun h₁ _ hw₁ _ => absurd hw₁ (none h₁)⟩

/-- On the Paid class G2, quotient uniqueness at the helper is
exactly there being no witness-shaped owner at all. -/
theorem quotientUnique_G2_paidClass_iff_no_witness (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cG (17833 + 32768 * z)) ↔
      ∀ h, ¬ WitnessOwner h (CGRowArithmetic.cG (17833 + 32768 * z)) :=
  CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.symm.trans
    (witnessOwnerUnique_G2_paidClass_iff_no_witness z)

/-- On the Paid class G2, quotient uniqueness at the helper is
exactly not-Discounted there. -/
theorem quotientUnique_G2_paidClass_iff_not_discounted (z : ℕ) :
    QuotientUnique (CGRowArithmetic.cG (17833 + 32768 * z)) ↔ ¬ Discounted (CGRowArithmetic.cG (17833 + 32768 * z)) := by
  constructor
  · intro quot disc
    obtain ⟨-, h, hw⟩ :=
      CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.1 disc
    exact (quotientUnique_G2_paidClass_iff_no_witness z).1 quot h hw
  · intro ndisc
    refine (quotientUnique_G2_paidClass_iff_no_witness z).2
      (fun h hw => ndisc ?_)
    exact CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.2
      ⟨CGResidualArithmetic.own_one_G _, h, hw⟩

/-- On row A, quotient uniqueness at the helper is exactly
there being no witness-shaped owner at all. -/
theorem quotientUnique_A_iff_no_witness (t : ℕ) :
    QuotientUnique (CGSixRowPriceIff.cA t) ↔
      ∀ h, ¬ WitnessOwner h (CGSixRowPriceIff.cA t) :=
  CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.symm.trans
    (CGWitnessUniqueRows.witnessOwnerUnique_cA_iff_no_witness t)

/-- On row B, quotient uniqueness at the helper is exactly
there being no witness-shaped owner at all. -/
theorem quotientUnique_B_iff_no_witness (t : ℕ) :
    QuotientUnique (CGSixRowPriceIff.cB t) ↔
      ∀ h, ¬ WitnessOwner h (CGSixRowPriceIff.cB t) :=
  CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.symm.trans
    (CGWitnessUniqueRows.witnessOwnerUnique_cB_iff_no_witness t)

#print axioms witnessOwnerUnique_C_paidClass_iff_no_witness
#print axioms quotientUnique_G2_paidClass_iff_not_discounted
#print axioms quotientUnique_A_iff_no_witness

end CollatzConjecture.CGPaidClassUnique
