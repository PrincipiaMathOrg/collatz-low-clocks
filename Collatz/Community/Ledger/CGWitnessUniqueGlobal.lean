import Collatz.Community.Ledger.CGWitnessUniqueRows

/-! Global form of witness-owner uniqueness for the conditional
discount test (notes n-2d3dd0019b, n-43c0fecfba), assembling
`CGWitnessUniqueRows`. `WitnessOwnerUnique c` for every `c` is
equivalent to the seven row conditions: no witness-shaped owner on
rows A/B, and on each row C-G, Paid implies no witness-shaped owner
plus witness-shaped owners are subsingleton. Under uniqueness at a
row C-G helper, `Discounted` there is equivalent to the matching
owner not being Paid at the stock, and likewise the Batch price
comparison. Whether `WitnessOwnerUnique` itself holds, the
necessity projection over all 71 forms, and the full two iff
statements remain open; no claim that an unpaid-row witness is
satisfiable. -/
namespace CollatzConjecture.CGWitnessUniqueGlobal
open Row314BatchPointed (Discounted weight)
open CGTerminalWitnessUnique (WitnessOwner WitnessOwnerUnique)


/-- Global witness-owner uniqueness is exactly the seven row
conditions. -/
theorem forall_witnessOwnerUnique_iff :
    (∀ c, WitnessOwnerUnique c) ↔
    (∀ t h, ¬ WitnessOwner h (CGSixRowPriceIff.cA t)) ∧
    (∀ t h, ¬ WitnessOwner h (CGSixRowPriceIff.cB t)) ∧
    (∀ t, (Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hC t) →
        ∀ x, ¬ WitnessOwner x (CGRowArithmetic.cC t)) ∧
      ∀ x y, WitnessOwner x (CGRowArithmetic.cC t) → WitnessOwner y (CGRowArithmetic.cC t) → x = y) ∧
    (∀ t, (Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hD t) →
        ∀ x, ¬ WitnessOwner x (CGRowArithmetic.cD t)) ∧
      ∀ x y, WitnessOwner x (CGRowArithmetic.cD t) → WitnessOwner y (CGRowArithmetic.cD t) → x = y) ∧
    (∀ t, (Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hE t) →
        ∀ x, ¬ WitnessOwner x (CGRowArithmetic.cE t)) ∧
      ∀ x y, WitnessOwner x (CGRowArithmetic.cE t) → WitnessOwner y (CGRowArithmetic.cE t) → x = y) ∧
    (∀ t, (Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hF t) →
        ∀ x, ¬ WitnessOwner x (CGRowArithmetic.cF t)) ∧
      ∀ x y, WitnessOwner x (CGRowArithmetic.cF t) → WitnessOwner y (CGRowArithmetic.cF t) → x = y) ∧
    (∀ t, (Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hG t) →
        ∀ x, ¬ WitnessOwner x (CGRowArithmetic.cG t)) ∧
      ∀ x y, WitnessOwner x (CGRowArithmetic.cG t) → WitnessOwner y (CGRowArithmetic.cG t) → x = y) := by
  constructor
  · intro hall
    refine ⟨fun t => (CGWitnessUniqueRows.witnessOwnerUnique_cA_iff_no_witness t).1 (hall _),
      fun t => (CGWitnessUniqueRows.witnessOwnerUnique_cB_iff_no_witness t).1 (hall _), ?_, ?_, ?_, ?_, ?_⟩
    · exact fun t => (CGWitnessUniqueRows.witnessOwnerUnique_cC_iff t).1 (hall _)
    · exact fun t => (CGWitnessUniqueRows.witnessOwnerUnique_cD_iff t).1 (hall _)
    · exact fun t => (CGWitnessUniqueRows.witnessOwnerUnique_cE_iff t).1 (hall _)
    · exact fun t => (CGWitnessUniqueRows.witnessOwnerUnique_cF_iff t).1 (hall _)
    · exact fun t => (CGWitnessUniqueRows.witnessOwnerUnique_cG_iff t).1 (hall _)
  · rintro ⟨hA, hB, hC, hD, hE, hF, hG⟩ c
    refine ⟨fun x t hw hc => absurd (hc ▸ hw) (hA t x),
      fun x t hw hc => absurd (hc ▸ hw) (hB t x), ?_, ?_, ?_, ?_, ?_⟩
    · intro x t hw hc
      subst hc
      by_cases paid : Row314CommonRank.Paid
          CGWitnessSufficiency.stock (CGWholeClassMergers.hC t)
      · exact absurd hw ((hC t).1 paid x)
      · exact (hC t).2 x (CGWholeClassMergers.hC t) hw
          ((CGWitnessOwnerRows.witnessOwner_C_iff_not_paid t).2 paid)
    · intro x t hw hc
      subst hc
      by_cases paid : Row314CommonRank.Paid
          CGWitnessSufficiency.stock (CGWholeClassMergers.hD t)
      · exact absurd hw ((hD t).1 paid x)
      · exact (hD t).2 x (CGWholeClassMergers.hD t) hw
          ((CGWitnessOwnerRows.witnessOwner_D_iff_not_paid t).2 paid)
    · intro x t hw hc
      subst hc
      by_cases paid : Row314CommonRank.Paid
          CGWitnessSufficiency.stock (CGWholeClassMergers.hE t)
      · exact absurd hw ((hE t).1 paid x)
      · exact (hE t).2 x (CGWholeClassMergers.hE t) hw
          ((CGWitnessOwnerRows.witnessOwner_E_iff_not_paid t).2 paid)
    · intro x t hw hc
      subst hc
      by_cases paid : Row314CommonRank.Paid
          CGWitnessSufficiency.stock (CGWholeClassMergers.hF t)
      · exact absurd hw ((hF t).1 paid x)
      · exact (hF t).2 x (CGWholeClassMergers.hF t) hw
          ((CGWitnessOwnerRows.witnessOwner_F_iff_not_paid t).2 paid)
    · intro x t hw hc
      subst hc
      by_cases paid : Row314CommonRank.Paid
          CGWitnessSufficiency.stock (CGWholeClassMergers.hG t)
      · exact absurd hw ((hG t).1 paid x)
      · exact (hG t).2 x (CGWholeClassMergers.hG t) hw
          ((CGWitnessOwnerRows.witnessOwner_G_iff_not_paid t).2 paid)

/-- Under uniqueness at row C, Discounted is exactly not-Paid. -/
theorem discounted_cC_iff_not_paid_of_unique (t : ℕ)
    (uniq : WitnessOwnerUnique (CGRowArithmetic.cC t)) :
    Discounted (CGRowArithmetic.cC t) ↔
      ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hC t) := by
  constructor
  · intro disc paid
    obtain ⟨-, x, hw⟩ :=
      CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.1 disc
    exact ((CGWitnessUniqueRows.witnessOwnerUnique_cC_iff t).1
      uniq).1 paid x hw
  · intro unpaid
    exact CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.2
      ⟨CGResidualArithmetic.own_one_C t, CGWholeClassMergers.hC t,
        (CGWitnessOwnerRows.witnessOwner_C_iff_not_paid t).2 unpaid⟩

/-- Under uniqueness at row C, the Batch price comparison is
exactly not-Paid. -/
theorem price_cC_iff_not_paid_of_unique (t : ℕ)
    (uniq : WitnessOwnerUnique (CGRowArithmetic.cC t)) :
    weight (CGRowArithmetic.cC t) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wC t)) ↔
      ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hC t) :=
  (CGPriceIff.price_iff_C t).trans
    (discounted_cC_iff_not_paid_of_unique t uniq)


/-- Under uniqueness at row D, Discounted is exactly not-Paid. -/
theorem discounted_cD_iff_not_paid_of_unique (t : ℕ)
    (uniq : WitnessOwnerUnique (CGRowArithmetic.cD t)) :
    Discounted (CGRowArithmetic.cD t) ↔
      ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hD t) := by
  constructor
  · intro disc paid
    obtain ⟨-, x, hw⟩ :=
      CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.1 disc
    exact ((CGWitnessUniqueRows.witnessOwnerUnique_cD_iff t).1
      uniq).1 paid x hw
  · intro unpaid
    exact CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.2
      ⟨CGResidualArithmetic.own_one_D t, CGWholeClassMergers.hD t,
        (CGWitnessOwnerRows.witnessOwner_D_iff_not_paid t).2 unpaid⟩

/-- Under uniqueness at row D, the Batch price comparison is
exactly not-Paid. -/
theorem price_cD_iff_not_paid_of_unique (t : ℕ)
    (uniq : WitnessOwnerUnique (CGRowArithmetic.cD t)) :
    weight (CGRowArithmetic.cD t) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wD t)) ↔
      ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hD t) :=
  (CGPriceIff.price_iff_D t).trans
    (discounted_cD_iff_not_paid_of_unique t uniq)


/-- Under uniqueness at row E, Discounted is exactly not-Paid. -/
theorem discounted_cE_iff_not_paid_of_unique (t : ℕ)
    (uniq : WitnessOwnerUnique (CGRowArithmetic.cE t)) :
    Discounted (CGRowArithmetic.cE t) ↔
      ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hE t) := by
  constructor
  · intro disc paid
    obtain ⟨-, x, hw⟩ :=
      CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.1 disc
    exact ((CGWitnessUniqueRows.witnessOwnerUnique_cE_iff t).1
      uniq).1 paid x hw
  · intro unpaid
    exact CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.2
      ⟨CGResidualArithmetic.own_one_E t, CGWholeClassMergers.hE t,
        (CGWitnessOwnerRows.witnessOwner_E_iff_not_paid t).2 unpaid⟩

/-- Under uniqueness at row E, the Batch price comparison is
exactly not-Paid. -/
theorem price_cE_iff_not_paid_of_unique (t : ℕ)
    (uniq : WitnessOwnerUnique (CGRowArithmetic.cE t)) :
    weight (CGRowArithmetic.cE t) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wE t)) ↔
      ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hE t) :=
  (CGPriceIff.price_iff_E t).trans
    (discounted_cE_iff_not_paid_of_unique t uniq)


/-- Under uniqueness at row F, Discounted is exactly not-Paid. -/
theorem discounted_cF_iff_not_paid_of_unique (t : ℕ)
    (uniq : WitnessOwnerUnique (CGRowArithmetic.cF t)) :
    Discounted (CGRowArithmetic.cF t) ↔
      ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hF t) := by
  constructor
  · intro disc paid
    obtain ⟨-, x, hw⟩ :=
      CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.1 disc
    exact ((CGWitnessUniqueRows.witnessOwnerUnique_cF_iff t).1
      uniq).1 paid x hw
  · intro unpaid
    exact CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.2
      ⟨CGResidualArithmetic.own_one_F t, CGWholeClassMergers.hF t,
        (CGWitnessOwnerRows.witnessOwner_F_iff_not_paid t).2 unpaid⟩

/-- Under uniqueness at row F, the Batch price comparison is
exactly not-Paid. -/
theorem price_cF_iff_not_paid_of_unique (t : ℕ)
    (uniq : WitnessOwnerUnique (CGRowArithmetic.cF t)) :
    weight (CGRowArithmetic.cF t) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wF t)) ↔
      ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hF t) :=
  (CGPriceIff.price_iff_F t).trans
    (discounted_cF_iff_not_paid_of_unique t uniq)


/-- Under uniqueness at row G, Discounted is exactly not-Paid. -/
theorem discounted_cG_iff_not_paid_of_unique (t : ℕ)
    (uniq : WitnessOwnerUnique (CGRowArithmetic.cG t)) :
    Discounted (CGRowArithmetic.cG t) ↔
      ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hG t) := by
  constructor
  · intro disc paid
    obtain ⟨-, x, hw⟩ :=
      CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.1 disc
    exact ((CGWitnessUniqueRows.witnessOwnerUnique_cG_iff t).1
      uniq).1 paid x hw
  · intro unpaid
    exact CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.2
      ⟨CGResidualArithmetic.own_one_G t, CGWholeClassMergers.hG t,
        (CGWitnessOwnerRows.witnessOwner_G_iff_not_paid t).2 unpaid⟩

/-- Under uniqueness at row G, the Batch price comparison is
exactly not-Paid. -/
theorem price_cG_iff_not_paid_of_unique (t : ℕ)
    (uniq : WitnessOwnerUnique (CGRowArithmetic.cG t)) :
    weight (CGRowArithmetic.cG t) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wG t)) ↔
      ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock (CGWholeClassMergers.hG t) :=
  (CGPriceIff.price_iff_G t).trans
    (discounted_cG_iff_not_paid_of_unique t uniq)


#print axioms forall_witnessOwnerUnique_iff
#print axioms discounted_cC_iff_not_paid_of_unique
#print axioms discounted_cG_iff_not_paid_of_unique
#print axioms price_cC_iff_not_paid_of_unique
#print axioms price_cG_iff_not_paid_of_unique

end CollatzConjecture.CGWitnessUniqueGlobal
