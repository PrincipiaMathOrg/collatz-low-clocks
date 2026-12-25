import Collatz.Community.Ledger.CGPriceIff

/-! Unified unpaid-row witness sufficiency for rows C-G of the 71 pure
binary-slope helper forms (notes n-2d3dd0019b, n-43c0fecfba), plus the
row-wise contrapositives. `UnpaidRow c w` is the existential over the
five progressions C-G matching `(c, w)` with the row owner not Paid at
the original stock `S`. It implies `Discounted c` (via
`CGTerminal.discounted_*`) and the strict Batch price comparison
`weight c < weight (buyer w)` (via `CGPriceIff.cheaper_of_not_paid_*`).
Contrapositively, on each row, not-Discounted or not-cheaper implies
the row owner is Paid at `S`. The necessity projection (Discounted on
an arbitrary 71-form implies an unpaid-row witness) and hence the
full two iff statements of the part remain open; no claim that an
unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGWitnessSufficiency
open Row314BatchPointed (Discounted weight)
open Row314TwoFamilyIndependentPointed (fee)

/-- The original stock at which row owners are tested for Paid. -/
noncomputable abbrev stock : ℕ → ℕ :=
  Row314CostedPointed.oldWeight Row314FootRank.high fee

/-- Existential unpaid-row witness over rows C-G matching `(c, w)`. -/
def UnpaidRow (c w : ℕ) : Prop :=
  (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
    ¬ Row314CommonRank.Paid stock (CGWholeClassMergers.hC t)) ∨
  (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
    ¬ Row314CommonRank.Paid stock (CGWholeClassMergers.hD t)) ∨
  (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
    ¬ Row314CommonRank.Paid stock (CGWholeClassMergers.hE t)) ∨
  (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
    ¬ Row314CommonRank.Paid stock (CGWholeClassMergers.hF t)) ∨
  (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
    ¬ Row314CommonRank.Paid stock (CGWholeClassMergers.hG t))

theorem discounted_of_unpaidRow {c w : ℕ} (hit : UnpaidRow c w) :
    Discounted c := by
  rcases hit with ⟨t, rfl, -, unpaid⟩ | ⟨t, rfl, -, unpaid⟩ |
    ⟨t, rfl, -, unpaid⟩ | ⟨t, rfl, -, unpaid⟩ | ⟨t, rfl, -, unpaid⟩
  · exact CGTerminal.discounted_C t unpaid
  · exact CGTerminal.discounted_D t unpaid
  · exact CGTerminal.discounted_E t unpaid
  · exact CGTerminal.discounted_F t unpaid
  · exact CGTerminal.discounted_G t unpaid

theorem cheaper_of_unpaidRow {c w : ℕ} (hit : UnpaidRow c w) :
    weight c < weight (CGRowArithmetic.buyer w) := by
  rcases hit with ⟨t, rfl, rfl, unpaid⟩ | ⟨t, rfl, rfl, unpaid⟩ |
    ⟨t, rfl, rfl, unpaid⟩ | ⟨t, rfl, rfl, unpaid⟩ | ⟨t, rfl, rfl, unpaid⟩
  · exact CGPriceIff.cheaper_of_not_paid_C t unpaid
  · exact CGPriceIff.cheaper_of_not_paid_D t unpaid
  · exact CGPriceIff.cheaper_of_not_paid_E t unpaid
  · exact CGPriceIff.cheaper_of_not_paid_F t unpaid
  · exact CGPriceIff.cheaper_of_not_paid_G t unpaid

/-- Sufficiency packaged: an unpaid-row witness gives both the
discount and the strict Batch price comparison. -/
theorem discounted_and_cheaper_of_unpaidRow {c w : ℕ}
    (hit : UnpaidRow c w) :
    Discounted c ∧ weight c < weight (CGRowArithmetic.buyer w) :=
  ⟨discounted_of_unpaidRow hit, cheaper_of_unpaidRow hit⟩

/-- Row-wise contrapositive: if a row helper is not Discounted, its
owner is Paid at the original stock. -/
theorem paid_of_not_discounted_C (t : ℕ)
    (ordinary : ¬ Discounted (CGRowArithmetic.cC t)) :
    Row314CommonRank.Paid stock (CGWholeClassMergers.hC t) := by
  by_contra unpaid
  exact ordinary (CGTerminal.discounted_C t unpaid)

theorem paid_of_not_discounted_D (t : ℕ)
    (ordinary : ¬ Discounted (CGRowArithmetic.cD t)) :
    Row314CommonRank.Paid stock (CGWholeClassMergers.hD t) := by
  by_contra unpaid
  exact ordinary (CGTerminal.discounted_D t unpaid)

theorem paid_of_not_discounted_E (t : ℕ)
    (ordinary : ¬ Discounted (CGRowArithmetic.cE t)) :
    Row314CommonRank.Paid stock (CGWholeClassMergers.hE t) := by
  by_contra unpaid
  exact ordinary (CGTerminal.discounted_E t unpaid)

theorem paid_of_not_discounted_F (t : ℕ)
    (ordinary : ¬ Discounted (CGRowArithmetic.cF t)) :
    Row314CommonRank.Paid stock (CGWholeClassMergers.hF t) := by
  by_contra unpaid
  exact ordinary (CGTerminal.discounted_F t unpaid)

theorem paid_of_not_discounted_G (t : ℕ)
    (ordinary : ¬ Discounted (CGRowArithmetic.cG t)) :
    Row314CommonRank.Paid stock (CGWholeClassMergers.hG t) := by
  by_contra unpaid
  exact ordinary (CGTerminal.discounted_G t unpaid)

/-- Price form of the contrapositive, via `CGPriceIff.price_iff_*`:
if a row helper is not strictly cheaper than its buyer at the Batch
weight, its owner is Paid at the original stock. -/
theorem paid_of_not_cheaper_C (t : ℕ)
    (notcheap : ¬ weight (CGRowArithmetic.cC t) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wC t))) :
    Row314CommonRank.Paid stock (CGWholeClassMergers.hC t) :=
  paid_of_not_discounted_C t
    (fun hit => notcheap ((CGPriceIff.price_iff_C t).2 hit))

theorem paid_of_not_cheaper_D (t : ℕ)
    (notcheap : ¬ weight (CGRowArithmetic.cD t) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wD t))) :
    Row314CommonRank.Paid stock (CGWholeClassMergers.hD t) :=
  paid_of_not_discounted_D t
    (fun hit => notcheap ((CGPriceIff.price_iff_D t).2 hit))

theorem paid_of_not_cheaper_E (t : ℕ)
    (notcheap : ¬ weight (CGRowArithmetic.cE t) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wE t))) :
    Row314CommonRank.Paid stock (CGWholeClassMergers.hE t) :=
  paid_of_not_discounted_E t
    (fun hit => notcheap ((CGPriceIff.price_iff_E t).2 hit))

theorem paid_of_not_cheaper_F (t : ℕ)
    (notcheap : ¬ weight (CGRowArithmetic.cF t) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wF t))) :
    Row314CommonRank.Paid stock (CGWholeClassMergers.hF t) :=
  paid_of_not_discounted_F t
    (fun hit => notcheap ((CGPriceIff.price_iff_F t).2 hit))

theorem paid_of_not_cheaper_G (t : ℕ)
    (notcheap : ¬ weight (CGRowArithmetic.cG t) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wG t))) :
    Row314CommonRank.Paid stock (CGWholeClassMergers.hG t) :=
  paid_of_not_discounted_G t
    (fun hit => notcheap ((CGPriceIff.price_iff_G t).2 hit))

#print axioms discounted_of_unpaidRow
#print axioms cheaper_of_unpaidRow
#print axioms paid_of_not_discounted_C
#print axioms paid_of_not_cheaper_G

end CollatzConjecture.CGWitnessSufficiency
