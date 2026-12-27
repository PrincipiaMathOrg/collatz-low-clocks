import Collatz.Community.Ledger.CGWitnessQuotientUnique
import Collatz.Community.Ledger.CGSevenRowUnique

/-! The six Merged Paid classes of notes n-43c0fecfba
(`CGWholeClassMergers.paid_C/D/E/F/G1/G2`, Paid at every stock)
plugged into the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba). On each of the six classes
the matching row owner is not witness-shaped, and the existential
unpaid-row witness over rows C-G is false outright: a witness on
the same row would have to be at the same parameter (helper
progressions are injective, `CGWitnessUniqueRows.cC_inj` etc.),
contradicting Paid, and a witness on another row is excluded by
the pairwise disjointness of the seven rows
(`CGSevenRowUnique.not_C_and_D` etc., via `w % 6561`).
Consequently, under quotient-level witness-owner uniqueness
(`CGWitnessQuotientUnique.QuotientUnique`) at such a helper, it
is not Discounted and not strictly cheaper than its buyer at the
Batch weight. Whether `QuotientUnique` itself holds, the
necessity projection over all 71 forms, and the unconditional
full two iff statements remain open; no claim that an unpaid-row
witness is satisfiable anywhere. -/
namespace CollatzConjecture.CGPaidClassExclusion
open Row314BatchPointed (Discounted weight)
open CGTerminalWitnessUnique (WitnessOwner)
open CGWitnessQuotientUnique (QuotientUnique)

/-- On the Paid class C, the matching row owner is not
witness-shaped. -/
theorem not_witnessOwner_C_paidClass (z : ℕ) :
    ¬ WitnessOwner (CGWholeClassMergers.hC (195 + 512 * z))
      (CGRowArithmetic.cC (195 + 512 * z)) :=
  fun hw => (CGWitnessOwnerRows.witnessOwner_C_iff_not_paid _).1 hw
    (CGWholeClassMergers.paid_C CGWitnessSufficiency.stock z)

/-- On the Paid class D, the matching row owner is not
witness-shaped. -/
theorem not_witnessOwner_D_paidClass (z : ℕ) :
    ¬ WitnessOwner (CGWholeClassMergers.hD (291966710 + 536870912 * z))
      (CGRowArithmetic.cD (291966710 + 536870912 * z)) :=
  fun hw => (CGWitnessOwnerRows.witnessOwner_D_iff_not_paid _).1 hw
    (CGWholeClassMergers.paid_D CGWitnessSufficiency.stock z)

/-- On the Paid class E, the matching row owner is not
witness-shaped. -/
theorem not_witnessOwner_E_paidClass (z : ℕ) :
    ¬ WitnessOwner (CGWholeClassMergers.hE (2292411 + 8388608 * z))
      (CGRowArithmetic.cE (2292411 + 8388608 * z)) :=
  fun hw => (CGWitnessOwnerRows.witnessOwner_E_iff_not_paid _).1 hw
    (CGWholeClassMergers.paid_E CGWitnessSufficiency.stock z)

/-- On the Paid class F, the matching row owner is not
witness-shaped. -/
theorem not_witnessOwner_F_paidClass (z : ℕ) :
    ¬ WitnessOwner (CGWholeClassMergers.hF (7884817 + 8388608 * z))
      (CGRowArithmetic.cF (7884817 + 8388608 * z)) :=
  fun hw => (CGWitnessOwnerRows.witnessOwner_F_iff_not_paid _).1 hw
    (CGWholeClassMergers.paid_F CGWitnessSufficiency.stock z)

/-- On the Paid class G1, the matching row owner is not
witness-shaped. -/
theorem not_witnessOwner_G1_paidClass (z : ℕ) :
    ¬ WitnessOwner (CGWholeClassMergers.hG (10089 + 32768 * z))
      (CGRowArithmetic.cG (10089 + 32768 * z)) :=
  fun hw => (CGWitnessOwnerRows.witnessOwner_G_iff_not_paid _).1 hw
    (CGWholeClassMergers.paid_G1 CGWitnessSufficiency.stock z)

/-- On the Paid class G2, the matching row owner is not
witness-shaped. -/
theorem not_witnessOwner_G2_paidClass (z : ℕ) :
    ¬ WitnessOwner (CGWholeClassMergers.hG (17833 + 32768 * z))
      (CGRowArithmetic.cG (17833 + 32768 * z)) :=
  fun hw => (CGWitnessOwnerRows.witnessOwner_G_iff_not_paid _).1 hw
    (CGWholeClassMergers.paid_G2 CGWitnessSufficiency.stock z)

/-- On the Paid class C, there is no unpaid-row witness
over rows C-G at all. -/
theorem not_unpaidRow_C_paidClass (z : ℕ) :
    ¬ CGWitnessSufficiency.UnpaidRow
      (CGRowArithmetic.cC (195 + 512 * z))
      (CGRowArithmetic.wC (195 + 512 * z)) := by
  intro unpaid
  rcases unpaid with ⟨t, hc, hw, unpaid⟩ | ⟨t, hc, hw, unpaid⟩ |
    ⟨t, hc, hw, unpaid⟩ | ⟨t, hc, hw, unpaid⟩ |
    ⟨t, hc, hw, unpaid⟩
  · have ht : 195 + 512 * z = t := CGWitnessUniqueRows.cC_inj hc
    subst ht
    exact unpaid (CGWholeClassMergers.paid_C _ z)
  · exact CGSevenRowUnique.not_C_and_D ⟨195 + 512 * z, rfl, rfl⟩ ⟨t, hc, hw⟩
  · exact CGSevenRowUnique.not_C_and_E ⟨195 + 512 * z, rfl, rfl⟩ ⟨t, hc, hw⟩
  · exact CGSevenRowUnique.not_C_and_F ⟨195 + 512 * z, rfl, rfl⟩ ⟨t, hc, hw⟩
  · exact CGSevenRowUnique.not_C_and_G ⟨195 + 512 * z, rfl, rfl⟩ ⟨t, hc, hw⟩

/-- On the Paid class D, there is no unpaid-row witness
over rows C-G at all. -/
theorem not_unpaidRow_D_paidClass (z : ℕ) :
    ¬ CGWitnessSufficiency.UnpaidRow
      (CGRowArithmetic.cD (291966710 + 536870912 * z))
      (CGRowArithmetic.wD (291966710 + 536870912 * z)) := by
  intro unpaid
  rcases unpaid with ⟨t, hc, hw, unpaid⟩ | ⟨t, hc, hw, unpaid⟩ |
    ⟨t, hc, hw, unpaid⟩ | ⟨t, hc, hw, unpaid⟩ |
    ⟨t, hc, hw, unpaid⟩
  · exact CGSevenRowUnique.not_C_and_D ⟨t, hc, hw⟩ ⟨291966710 + 536870912 * z, rfl, rfl⟩
  · have ht : 291966710 + 536870912 * z = t := CGWitnessUniqueRows.cD_inj hc
    subst ht
    exact unpaid (CGWholeClassMergers.paid_D _ z)
  · exact CGSevenRowUnique.not_D_and_E ⟨291966710 + 536870912 * z, rfl, rfl⟩ ⟨t, hc, hw⟩
  · exact CGSevenRowUnique.not_D_and_F ⟨291966710 + 536870912 * z, rfl, rfl⟩ ⟨t, hc, hw⟩
  · exact CGSevenRowUnique.not_D_and_G ⟨291966710 + 536870912 * z, rfl, rfl⟩ ⟨t, hc, hw⟩

/-- On the Paid class E, there is no unpaid-row witness
over rows C-G at all. -/
theorem not_unpaidRow_E_paidClass (z : ℕ) :
    ¬ CGWitnessSufficiency.UnpaidRow
      (CGRowArithmetic.cE (2292411 + 8388608 * z))
      (CGRowArithmetic.wE (2292411 + 8388608 * z)) := by
  intro unpaid
  rcases unpaid with ⟨t, hc, hw, unpaid⟩ | ⟨t, hc, hw, unpaid⟩ |
    ⟨t, hc, hw, unpaid⟩ | ⟨t, hc, hw, unpaid⟩ |
    ⟨t, hc, hw, unpaid⟩
  · exact CGSevenRowUnique.not_C_and_E ⟨t, hc, hw⟩ ⟨2292411 + 8388608 * z, rfl, rfl⟩
  · exact CGSevenRowUnique.not_D_and_E ⟨t, hc, hw⟩ ⟨2292411 + 8388608 * z, rfl, rfl⟩
  · have ht : 2292411 + 8388608 * z = t := CGWitnessUniqueRows.cE_inj hc
    subst ht
    exact unpaid (CGWholeClassMergers.paid_E _ z)
  · exact CGSevenRowUnique.not_E_and_F ⟨2292411 + 8388608 * z, rfl, rfl⟩ ⟨t, hc, hw⟩
  · exact CGSevenRowUnique.not_E_and_G ⟨2292411 + 8388608 * z, rfl, rfl⟩ ⟨t, hc, hw⟩

/-- On the Paid class F, there is no unpaid-row witness
over rows C-G at all. -/
theorem not_unpaidRow_F_paidClass (z : ℕ) :
    ¬ CGWitnessSufficiency.UnpaidRow
      (CGRowArithmetic.cF (7884817 + 8388608 * z))
      (CGRowArithmetic.wF (7884817 + 8388608 * z)) := by
  intro unpaid
  rcases unpaid with ⟨t, hc, hw, unpaid⟩ | ⟨t, hc, hw, unpaid⟩ |
    ⟨t, hc, hw, unpaid⟩ | ⟨t, hc, hw, unpaid⟩ |
    ⟨t, hc, hw, unpaid⟩
  · exact CGSevenRowUnique.not_C_and_F ⟨t, hc, hw⟩ ⟨7884817 + 8388608 * z, rfl, rfl⟩
  · exact CGSevenRowUnique.not_D_and_F ⟨t, hc, hw⟩ ⟨7884817 + 8388608 * z, rfl, rfl⟩
  · exact CGSevenRowUnique.not_E_and_F ⟨t, hc, hw⟩ ⟨7884817 + 8388608 * z, rfl, rfl⟩
  · have ht : 7884817 + 8388608 * z = t := CGWitnessUniqueRows.cF_inj hc
    subst ht
    exact unpaid (CGWholeClassMergers.paid_F _ z)
  · exact CGSevenRowUnique.not_F_and_G ⟨7884817 + 8388608 * z, rfl, rfl⟩ ⟨t, hc, hw⟩

/-- On the Paid class G1, there is no unpaid-row witness
over rows C-G at all. -/
theorem not_unpaidRow_G1_paidClass (z : ℕ) :
    ¬ CGWitnessSufficiency.UnpaidRow
      (CGRowArithmetic.cG (10089 + 32768 * z))
      (CGRowArithmetic.wG (10089 + 32768 * z)) := by
  intro unpaid
  rcases unpaid with ⟨t, hc, hw, unpaid⟩ | ⟨t, hc, hw, unpaid⟩ |
    ⟨t, hc, hw, unpaid⟩ | ⟨t, hc, hw, unpaid⟩ |
    ⟨t, hc, hw, unpaid⟩
  · exact CGSevenRowUnique.not_C_and_G ⟨t, hc, hw⟩ ⟨10089 + 32768 * z, rfl, rfl⟩
  · exact CGSevenRowUnique.not_D_and_G ⟨t, hc, hw⟩ ⟨10089 + 32768 * z, rfl, rfl⟩
  · exact CGSevenRowUnique.not_E_and_G ⟨t, hc, hw⟩ ⟨10089 + 32768 * z, rfl, rfl⟩
  · exact CGSevenRowUnique.not_F_and_G ⟨t, hc, hw⟩ ⟨10089 + 32768 * z, rfl, rfl⟩
  · have ht : 10089 + 32768 * z = t := CGWitnessUniqueRows.cG_inj hc
    subst ht
    exact unpaid (CGWholeClassMergers.paid_G1 _ z)

/-- On the Paid class G2, there is no unpaid-row witness
over rows C-G at all. -/
theorem not_unpaidRow_G2_paidClass (z : ℕ) :
    ¬ CGWitnessSufficiency.UnpaidRow
      (CGRowArithmetic.cG (17833 + 32768 * z))
      (CGRowArithmetic.wG (17833 + 32768 * z)) := by
  intro unpaid
  rcases unpaid with ⟨t, hc, hw, unpaid⟩ | ⟨t, hc, hw, unpaid⟩ |
    ⟨t, hc, hw, unpaid⟩ | ⟨t, hc, hw, unpaid⟩ |
    ⟨t, hc, hw, unpaid⟩
  · exact CGSevenRowUnique.not_C_and_G ⟨t, hc, hw⟩ ⟨17833 + 32768 * z, rfl, rfl⟩
  · exact CGSevenRowUnique.not_D_and_G ⟨t, hc, hw⟩ ⟨17833 + 32768 * z, rfl, rfl⟩
  · exact CGSevenRowUnique.not_E_and_G ⟨t, hc, hw⟩ ⟨17833 + 32768 * z, rfl, rfl⟩
  · exact CGSevenRowUnique.not_F_and_G ⟨t, hc, hw⟩ ⟨17833 + 32768 * z, rfl, rfl⟩
  · have ht : 17833 + 32768 * z = t := CGWitnessUniqueRows.cG_inj hc
    subst ht
    exact unpaid (CGWholeClassMergers.paid_G2 _ z)

/-- Under quotient uniqueness at a Paid-class C helper, it
is not Discounted. -/
theorem not_discounted_C_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cC (195 + 512 * z))) :
    ¬ Discounted (CGRowArithmetic.cC (195 + 512 * z)) :=
  fun disc =>
    (CGWitnessUniqueGlobal.discounted_cC_iff_not_paid_of_unique _
      (CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.2
        quot)).1 disc
      (CGWholeClassMergers.paid_C _ z)

/-- Under quotient uniqueness at a Paid-class C helper, it
is not strictly cheaper than its buyer at the Batch weight. -/
theorem not_cheaper_C_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cC (195 + 512 * z))) :
    ¬ weight (CGRowArithmetic.cC (195 + 512 * z)) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wC (195 + 512 * z))) :=
  fun cheap =>
    (CGWitnessUniqueGlobal.price_cC_iff_not_paid_of_unique _
      (CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.2
        quot)).1 cheap
      (CGWholeClassMergers.paid_C _ z)

/-- Under quotient uniqueness at a Paid-class D helper, it
is not Discounted. -/
theorem not_discounted_D_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cD (291966710 + 536870912 * z))) :
    ¬ Discounted (CGRowArithmetic.cD (291966710 + 536870912 * z)) :=
  fun disc =>
    (CGWitnessUniqueGlobal.discounted_cD_iff_not_paid_of_unique _
      (CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.2
        quot)).1 disc
      (CGWholeClassMergers.paid_D _ z)

/-- Under quotient uniqueness at a Paid-class D helper, it
is not strictly cheaper than its buyer at the Batch weight. -/
theorem not_cheaper_D_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cD (291966710 + 536870912 * z))) :
    ¬ weight (CGRowArithmetic.cD (291966710 + 536870912 * z)) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wD (291966710 + 536870912 * z))) :=
  fun cheap =>
    (CGWitnessUniqueGlobal.price_cD_iff_not_paid_of_unique _
      (CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.2
        quot)).1 cheap
      (CGWholeClassMergers.paid_D _ z)

/-- Under quotient uniqueness at a Paid-class E helper, it
is not Discounted. -/
theorem not_discounted_E_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cE (2292411 + 8388608 * z))) :
    ¬ Discounted (CGRowArithmetic.cE (2292411 + 8388608 * z)) :=
  fun disc =>
    (CGWitnessUniqueGlobal.discounted_cE_iff_not_paid_of_unique _
      (CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.2
        quot)).1 disc
      (CGWholeClassMergers.paid_E _ z)

/-- Under quotient uniqueness at a Paid-class E helper, it
is not strictly cheaper than its buyer at the Batch weight. -/
theorem not_cheaper_E_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cE (2292411 + 8388608 * z))) :
    ¬ weight (CGRowArithmetic.cE (2292411 + 8388608 * z)) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wE (2292411 + 8388608 * z))) :=
  fun cheap =>
    (CGWitnessUniqueGlobal.price_cE_iff_not_paid_of_unique _
      (CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.2
        quot)).1 cheap
      (CGWholeClassMergers.paid_E _ z)

/-- Under quotient uniqueness at a Paid-class F helper, it
is not Discounted. -/
theorem not_discounted_F_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cF (7884817 + 8388608 * z))) :
    ¬ Discounted (CGRowArithmetic.cF (7884817 + 8388608 * z)) :=
  fun disc =>
    (CGWitnessUniqueGlobal.discounted_cF_iff_not_paid_of_unique _
      (CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.2
        quot)).1 disc
      (CGWholeClassMergers.paid_F _ z)

/-- Under quotient uniqueness at a Paid-class F helper, it
is not strictly cheaper than its buyer at the Batch weight. -/
theorem not_cheaper_F_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cF (7884817 + 8388608 * z))) :
    ¬ weight (CGRowArithmetic.cF (7884817 + 8388608 * z)) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wF (7884817 + 8388608 * z))) :=
  fun cheap =>
    (CGWitnessUniqueGlobal.price_cF_iff_not_paid_of_unique _
      (CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.2
        quot)).1 cheap
      (CGWholeClassMergers.paid_F _ z)

/-- Under quotient uniqueness at a Paid-class G1 helper, it
is not Discounted. -/
theorem not_discounted_G1_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cG (10089 + 32768 * z))) :
    ¬ Discounted (CGRowArithmetic.cG (10089 + 32768 * z)) :=
  fun disc =>
    (CGWitnessUniqueGlobal.discounted_cG_iff_not_paid_of_unique _
      (CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.2
        quot)).1 disc
      (CGWholeClassMergers.paid_G1 _ z)

/-- Under quotient uniqueness at a Paid-class G1 helper, it
is not strictly cheaper than its buyer at the Batch weight. -/
theorem not_cheaper_G1_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cG (10089 + 32768 * z))) :
    ¬ weight (CGRowArithmetic.cG (10089 + 32768 * z)) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wG (10089 + 32768 * z))) :=
  fun cheap =>
    (CGWitnessUniqueGlobal.price_cG_iff_not_paid_of_unique _
      (CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.2
        quot)).1 cheap
      (CGWholeClassMergers.paid_G1 _ z)

/-- Under quotient uniqueness at a Paid-class G2 helper, it
is not Discounted. -/
theorem not_discounted_G2_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cG (17833 + 32768 * z))) :
    ¬ Discounted (CGRowArithmetic.cG (17833 + 32768 * z)) :=
  fun disc =>
    (CGWitnessUniqueGlobal.discounted_cG_iff_not_paid_of_unique _
      (CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.2
        quot)).1 disc
      (CGWholeClassMergers.paid_G2 _ z)

/-- Under quotient uniqueness at a Paid-class G2 helper, it
is not strictly cheaper than its buyer at the Batch weight. -/
theorem not_cheaper_G2_paidClass_of_quotientUnique (z : ℕ)
    (quot : QuotientUnique (CGRowArithmetic.cG (17833 + 32768 * z))) :
    ¬ weight (CGRowArithmetic.cG (17833 + 32768 * z)) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wG (17833 + 32768 * z))) :=
  fun cheap =>
    (CGWitnessUniqueGlobal.price_cG_iff_not_paid_of_unique _
      (CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.2
        quot)).1 cheap
      (CGWholeClassMergers.paid_G2 _ z)

#print axioms not_witnessOwner_C_paidClass
#print axioms not_unpaidRow_C_paidClass
#print axioms not_unpaidRow_G2_paidClass
#print axioms not_discounted_C_paidClass_of_quotientUnique
#print axioms not_cheaper_G1_paidClass_of_quotientUnique

end CollatzConjecture.CGPaidClassExclusion
