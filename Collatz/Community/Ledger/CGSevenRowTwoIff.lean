import Collatz.Community.Ledger.CGWitnessUniqueGlobal
import Collatz.Community.Ledger.CGSevenRowPriceIff

/-! The two iff statements of the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba), restricted to the seven rows
A-G and conditional on witness-owner uniqueness at the helper.
Under `WitnessOwnerUnique c`, for `(c, w)` on one of the seven
rows, the strict Batch price comparison, `Discounted c`, and the
existential unpaid-row witness over rows C-G are all equivalent:
rows A/B are never Discounted under uniqueness, and on rows C-G
`Discounted` is exactly the matching owner not being Paid at the
stock (`CGWitnessUniqueGlobal`). Whether `WitnessOwnerUnique`
itself holds, the necessity projection over all 71 forms, and the
unconditional full two iff statements remain open; no claim that
an unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGSevenRowTwoIff
open Row314BatchPointed (Discounted weight)
open CGTerminalWitnessUnique (WitnessOwnerUnique)

/-- Under witness-owner uniqueness at `c`, on the seven rows
`Discounted c` is exactly an unpaid-row witness over rows C-G. -/
theorem discounted_iff_unpaidRow_of_sevenRow_of_unique {c w : ℕ}
    (uniq : WitnessOwnerUnique c)
    (hit : CGSevenRowPriceIff.SevenRow c w) :
    Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w := by
  rcases hit with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ |
    ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · constructor
    · intro disc
      exact absurd disc
        (CGWitnessOwnerRows.not_discounted_cA_of_unique t uniq)
    · intro unpaid
      exact absurd (CGWitnessSufficiency.discounted_of_unpaidRow unpaid)
        (CGWitnessOwnerRows.not_discounted_cA_of_unique t uniq)
  · constructor
    · intro disc
      exact absurd disc
        (CGWitnessOwnerRows.not_discounted_cB_of_unique t uniq)
    · intro unpaid
      exact absurd (CGWitnessSufficiency.discounted_of_unpaidRow unpaid)
        (CGWitnessOwnerRows.not_discounted_cB_of_unique t uniq)
  · constructor
    · intro disc
      exact Or.inl ⟨t, rfl, rfl,
        (CGWitnessUniqueGlobal.discounted_cC_iff_not_paid_of_unique
          t uniq).1 disc⟩
    · intro unpaid
      exact CGWitnessSufficiency.discounted_of_unpaidRow unpaid
  · constructor
    · intro disc
      exact Or.inr (Or.inl ⟨t, rfl, rfl,
        (CGWitnessUniqueGlobal.discounted_cD_iff_not_paid_of_unique
          t uniq).1 disc⟩)
    · intro unpaid
      exact CGWitnessSufficiency.discounted_of_unpaidRow unpaid
  · constructor
    · intro disc
      exact Or.inr (Or.inr (Or.inl ⟨t, rfl, rfl,
        (CGWitnessUniqueGlobal.discounted_cE_iff_not_paid_of_unique
          t uniq).1 disc⟩))
    · intro unpaid
      exact CGWitnessSufficiency.discounted_of_unpaidRow unpaid
  · constructor
    · intro disc
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl, rfl,
        (CGWitnessUniqueGlobal.discounted_cF_iff_not_paid_of_unique
          t uniq).1 disc⟩)))
    · intro unpaid
      exact CGWitnessSufficiency.discounted_of_unpaidRow unpaid
  · constructor
    · intro disc
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, rfl, rfl,
        (CGWitnessUniqueGlobal.discounted_cG_iff_not_paid_of_unique
          t uniq).1 disc⟩)))
    · intro unpaid
      exact CGWitnessSufficiency.discounted_of_unpaidRow unpaid

/-- Under witness-owner uniqueness at `c`, on the seven rows the
strict Batch price comparison is exactly an unpaid-row witness. -/
theorem price_iff_unpaidRow_of_sevenRow_of_unique {c w : ℕ}
    (uniq : WitnessOwnerUnique c)
    (hit : CGSevenRowPriceIff.SevenRow c w) :
    weight c < weight (CGRowArithmetic.buyer w) ↔
      CGWitnessSufficiency.UnpaidRow c w :=
  (CGSevenRowPriceIff.price_iff_of_sevenRow hit).trans
    (discounted_iff_unpaidRow_of_sevenRow_of_unique uniq hit)

/-- The two iff statements together, on the seven rows, under
witness-owner uniqueness at `c`. -/
theorem two_iff_of_sevenRow_of_unique {c w : ℕ}
    (uniq : WitnessOwnerUnique c)
    (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔ Discounted c) ∧
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
    (weight c < weight (CGRowArithmetic.buyer w) ↔
      CGWitnessSufficiency.UnpaidRow c w) :=
  ⟨CGSevenRowPriceIff.price_iff_of_sevenRow hit,
    discounted_iff_unpaidRow_of_sevenRow_of_unique uniq hit,
    price_iff_unpaidRow_of_sevenRow_of_unique uniq hit⟩

#print axioms discounted_iff_unpaidRow_of_sevenRow_of_unique
#print axioms price_iff_unpaidRow_of_sevenRow_of_unique
#print axioms two_iff_of_sevenRow_of_unique

end CollatzConjecture.CGSevenRowTwoIff
