import Collatz.Community.Ledger.CGSevenRowWitness

/-! Seven-row assembly for the conditional discount test (notes
n-2d3dd0019b, n-43c0fecfba): completes row identification by
`w % 6561` for rows C-G (A and B are in `CGSevenRowWitness`), and
packages what is known on a `SevenRow` match. An unpaid C-G witness
gives `SevenRow`, `Discounted`, the strict Batch price comparison
and a C-G residue. Contrapositively, a seven-row helper that is not
Discounted (equivalently, by the landed first iff, not strictly
cheaper than its buyer) has every matching C-G row owner Paid at
the original stock; and if all matching C-G owners are Paid there
is no unpaid-row witness. A Discounted seven-row helper is cheaper,
has a seven-row residue, and unpacks to a residual owner witness.
The necessity projection (Discounted on a 71-form implies an unpaid
C-G witness) and hence the full two iff statements remain open; no
claim that an unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGSevenRowAssembly
open Row314BatchPointed (Discounted weight)

theorem sevenRow_eq_C_of_w_mod {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (res : w % 6561 = 3504) :
    ∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t := by
  rcases hit with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | hitC | ⟨t, -, rfl⟩ |
    ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
  · rw [CGSevenRowWitness.wA_mod] at res; omega
  · rw [CGSevenRowWitness.wB_mod] at res; omega
  · exact hitC
  · rw [CGSevenRowWitness.wD_mod] at res; omega
  · rw [CGSevenRowWitness.wE_mod] at res; omega
  · rw [CGSevenRowWitness.wF_mod] at res; omega
  · rw [CGSevenRowWitness.wG_mod] at res; omega

theorem sevenRow_eq_D_of_w_mod {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (res : w % 6561 = 6310) :
    ∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t := by
  rcases hit with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | hitD |
    ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
  · rw [CGSevenRowWitness.wA_mod] at res; omega
  · rw [CGSevenRowWitness.wB_mod] at res; omega
  · rw [CGSevenRowWitness.wC_mod] at res; omega
  · exact hitD
  · rw [CGSevenRowWitness.wE_mod] at res; omega
  · rw [CGSevenRowWitness.wF_mod] at res; omega
  · rw [CGSevenRowWitness.wG_mod] at res; omega

theorem sevenRow_eq_E_of_w_mod {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (res : w % 6561 = 6395) :
    ∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t := by
  rcases hit with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ |
    ⟨t, -, rfl⟩ | hitE | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
  · rw [CGSevenRowWitness.wA_mod] at res; omega
  · rw [CGSevenRowWitness.wB_mod] at res; omega
  · rw [CGSevenRowWitness.wC_mod] at res; omega
  · rw [CGSevenRowWitness.wD_mod] at res; omega
  · exact hitE
  · rw [CGSevenRowWitness.wF_mod] at res; omega
  · rw [CGSevenRowWitness.wG_mod] at res; omega

theorem sevenRow_eq_F_of_w_mod {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (res : w % 6561 = 2021) :
    ∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t := by
  rcases hit with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ |
    ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | hitF | ⟨t, -, rfl⟩
  · rw [CGSevenRowWitness.wA_mod] at res; omega
  · rw [CGSevenRowWitness.wB_mod] at res; omega
  · rw [CGSevenRowWitness.wC_mod] at res; omega
  · rw [CGSevenRowWitness.wD_mod] at res; omega
  · rw [CGSevenRowWitness.wE_mod] at res; omega
  · exact hitF
  · rw [CGSevenRowWitness.wG_mod] at res; omega

theorem sevenRow_eq_G_of_w_mod {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (res : w % 6561 = 3427) :
    ∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t := by
  rcases hit with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ |
    ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | hitG
  · rw [CGSevenRowWitness.wA_mod] at res; omega
  · rw [CGSevenRowWitness.wB_mod] at res; omega
  · rw [CGSevenRowWitness.wC_mod] at res; omega
  · rw [CGSevenRowWitness.wD_mod] at res; omega
  · rw [CGSevenRowWitness.wE_mod] at res; omega
  · rw [CGSevenRowWitness.wF_mod] at res; omega
  · exact hitG

/-- Unified contrapositive on a seven-row match: not Discounted
implies every matching C-G row owner is Paid at the original stock. -/
theorem paid_of_not_discounted_sevenRow {c w : ℕ}
    (_hit : CGSevenRowPriceIff.SevenRow c w)
    (ordinary : ¬ Discounted c) :
    (∀ t, c = CGRowArithmetic.cC t →
      Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hC t)) ∧
    (∀ t, c = CGRowArithmetic.cD t →
      Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hD t)) ∧
    (∀ t, c = CGRowArithmetic.cE t →
      Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hE t)) ∧
    (∀ t, c = CGRowArithmetic.cF t →
      Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hF t)) ∧
    (∀ t, c = CGRowArithmetic.cG t →
      Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hG t)) := by
  refine ⟨fun t hc => ?_, fun t hc => ?_, fun t hc => ?_,
    fun t hc => ?_, fun t hc => ?_⟩ <;> subst hc
  · exact CGWitnessSufficiency.paid_of_not_discounted_C t ordinary
  · exact CGWitnessSufficiency.paid_of_not_discounted_D t ordinary
  · exact CGWitnessSufficiency.paid_of_not_discounted_E t ordinary
  · exact CGWitnessSufficiency.paid_of_not_discounted_F t ordinary
  · exact CGWitnessSufficiency.paid_of_not_discounted_G t ordinary

/-- Price form: not strictly cheaper than the buyer implies every
matching C-G row owner is Paid at the original stock. -/
theorem paid_of_not_cheaper_sevenRow {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w)
    (notcheap : ¬ weight c < weight (CGRowArithmetic.buyer w)) :
    (∀ t, c = CGRowArithmetic.cC t →
      Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hC t)) ∧
    (∀ t, c = CGRowArithmetic.cD t →
      Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hD t)) ∧
    (∀ t, c = CGRowArithmetic.cE t →
      Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hE t)) ∧
    (∀ t, c = CGRowArithmetic.cF t →
      Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hF t)) ∧
    (∀ t, c = CGRowArithmetic.cG t →
      Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hG t)) :=
  paid_of_not_discounted_sevenRow hit
    (fun disc => notcheap
      ((CGSevenRowPriceIff.price_iff_of_sevenRow hit).2 disc))

/-- If all matching C-G row owners are Paid, no unpaid witness. -/
theorem not_unpaidRow_of_paid {c w : ℕ}
    (paidC : ∀ t, c = CGRowArithmetic.cC t →
      Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hC t))
    (paidD : ∀ t, c = CGRowArithmetic.cD t →
      Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hD t))
    (paidE : ∀ t, c = CGRowArithmetic.cE t →
      Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hE t))
    (paidF : ∀ t, c = CGRowArithmetic.cF t →
      Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hF t))
    (paidG : ∀ t, c = CGRowArithmetic.cG t →
      Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hG t)) :
    ¬ CGWitnessSufficiency.UnpaidRow c w := by
  rintro (⟨t, hc, -, unpaid⟩ | ⟨t, hc, -, unpaid⟩ |
    ⟨t, hc, -, unpaid⟩ | ⟨t, hc, -, unpaid⟩ | ⟨t, hc, -, unpaid⟩)
  · exact unpaid (paidC t hc)
  · exact unpaid (paidD t hc)
  · exact unpaid (paidE t hc)
  · exact unpaid (paidF t hc)
  · exact unpaid (paidG t hc)

/-- Unpaid witness package: seven-row match, Discounted, strict
price comparison, and a C-G residue. -/
theorem unpaidRow_package {c w : ℕ}
    (hit : CGWitnessSufficiency.UnpaidRow c w) :
    CGSevenRowPriceIff.SevenRow c w ∧ Discounted c ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      (w % 6561 = 3504 ∨ w % 6561 = 6310 ∨ w % 6561 = 6395 ∨
        w % 6561 = 2021 ∨ w % 6561 = 3427) :=
  ⟨CGSevenRowPriceIff.sevenRow_of_unpaidRow hit,
    CGWitnessSufficiency.discounted_of_unpaidRow hit,
    CGWitnessSufficiency.cheaper_of_unpaidRow hit,
    CGSevenRowWitness.unpaidRow_w_mod hit⟩

/-- Discounted seven-row package: strict price comparison, a
seven-row residue, and the residual owner witness. -/
theorem discounted_sevenRow_package {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (disc : Discounted c) :
    weight c < weight (CGRowArithmetic.buyer w) ∧
      (w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
        w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
        w % 6561 = 3427) ∧
      Row314OwnTwoLift.OwnOne c ∧
      ∃ h, Row314CommonRank.Guard h ∧
        Row314BatchPointed.Residual h ∧ h % 8 = 7 ∧
        Row314CostedPointed.terminal h c ∧
        CGWitnessSufficiency.stock (Row314CommonRank.parent h) ≤
          CGWitnessSufficiency.stock c :=
  ⟨(CGSevenRowPriceIff.price_iff_of_sevenRow hit).2 disc,
    CGSevenRowWitness.sevenRow_w_mod hit,
    CGSevenRowWitness.discounted_witness disc⟩

#print axioms sevenRow_eq_C_of_w_mod
#print axioms sevenRow_eq_G_of_w_mod
#print axioms paid_of_not_discounted_sevenRow
#print axioms paid_of_not_cheaper_sevenRow
#print axioms not_unpaidRow_of_paid
#print axioms unpaidRow_package
#print axioms discounted_sevenRow_package

end CollatzConjecture.CGSevenRowAssembly
