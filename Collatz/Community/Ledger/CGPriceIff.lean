import Collatz.Community.Ledger.CGTerminal
import Collatz.Community.Ledger.Row314ExceptionalMenuTerms

/-! Price comparison on rows C-G of the 71 pure binary-slope helper
forms (notes n-2d3dd0019b, n-43c0fecfba): at the Batch weight,
`weight (c_row t) < weight (buyer (w_row t))` iff
`Discounted (c_row t)`. Discounted helpers compete at physical size
(`c < 2^30 * buyer`), retained helpers keep the unshielded stock
charge (`K * 2^96 * c <= weight c`, by `CGNotShield.not_shield_*` and
`Row314ExceptionalMenuTerms.unshielded_price`), and the buyer costs
exactly `K * (2^30 * buyer)`. Combined with `CGTerminal.discounted_*`,
not-Paid on a row implies the strict price comparison. The necessity
projection (Discounted on a 71-form implies a C-G row witness) and
hence the full two iff statements remain open. -/
namespace CollatzConjecture.CGPriceIff
open Row314BatchPointed (Discounted weight)
open Row314TwoFamilyIndependentPointed (fee)
open ThreeRow224Closed (scale)

private noncomputable local instance : DecidablePred Discounted :=
  fun c => Classical.propDecidable (Discounted c)

theorem buyer_eq_B (w : ℕ) :
    CGRowArithmetic.buyer w =
      Row314ExceptionalMenuTerms.B.value w := rfl

theorem weight_buyer (w : ℕ) :
    weight (CGRowArithmetic.buyer w) =
      Row314CostedPointed.K * (2 ^ 30 * CGRowArithmetic.buyer w) := by
  rw [buyer_eq_B]
  exact Row314ExceptionalMenuTerms.buyer_price w

theorem weight_of_discounted {c : ℕ} (hit : Discounted c) :
    weight c = c := by
  change Row314OwnTwoLift.subsetWeight Discounted scale fee
    (Row314TariffBottom.ceiling Row314FootRank.high)
    Row314CostedPointed.K c = c
  exact Row314OwnTwoLift.subset_at_cheap
    Row314CostlyTerminalLift.admissible hit

/-- Generic row price test: physical-size discount versus the
unshielded retained charge, against a buyer priced at `K * 2^30 * b`. -/
theorem price_iff_of {c b : ℕ}
    (phase : c % 576 = 82)
    (free : ¬ Row314TwoFamilyIndependentFootprints.Shield c)
    (lt : b < c) (cap : c < 2 ^ 30 * b)
    (hb : weight b = Row314CostedPointed.K * (2 ^ 30 * b)) :
    weight c < weight b ↔ Discounted c := by
  constructor
  · intro cheap
    by_contra ordinary
    have retained := Row314ExceptionalMenuTerms.unshielded_price
      phase ordinary free
    rw [hb] at cheap
    have hlt : Row314CostedPointed.K * (2 ^ 30 * b) <
        Row314CostedPointed.K * (2 ^ 96 * c) := by
      apply Nat.mul_lt_mul_of_pos_left _ (Nat.succ_pos _)
      calc 2 ^ 30 * b < 2 ^ 30 * c :=
            Nat.mul_lt_mul_of_pos_left lt (by positivity)
        _ < 2 ^ 96 * c :=
            Nat.mul_lt_mul_of_pos_right (by norm_num) (by omega)
    omega
  · intro hit
    rw [weight_of_discounted hit, hb]
    calc c < 2 ^ 30 * b := cap
      _ ≤ Row314CostedPointed.K * (2 ^ 30 * b) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem price_iff_C (t : ℕ) :
    weight (CGRowArithmetic.cC t) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wC t)) ↔
      Discounted (CGRowArithmetic.cC t) :=
  price_iff_of (CGRowArithmetic.row_C t).1 (CGNotShield.not_shield_C t)
    (CGRowArithmetic.row_C t).2.2.2.2.2.1
    (CGRowArithmetic.row_C t).2.2.2.2.2.2 (weight_buyer _)

theorem price_iff_D (t : ℕ) :
    weight (CGRowArithmetic.cD t) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wD t)) ↔
      Discounted (CGRowArithmetic.cD t) :=
  price_iff_of (CGRowArithmetic.row_D t).1 (CGNotShield.not_shield_D t)
    (CGRowArithmetic.row_D t).2.2.2.2.2.1
    (CGRowArithmetic.row_D t).2.2.2.2.2.2 (weight_buyer _)

theorem price_iff_E (t : ℕ) :
    weight (CGRowArithmetic.cE t) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wE t)) ↔
      Discounted (CGRowArithmetic.cE t) :=
  price_iff_of (CGRowArithmetic.row_E t).1 (CGNotShield.not_shield_E t)
    (CGRowArithmetic.row_E t).2.2.2.2.2.1
    (CGRowArithmetic.row_E t).2.2.2.2.2.2 (weight_buyer _)

theorem price_iff_F (t : ℕ) :
    weight (CGRowArithmetic.cF t) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wF t)) ↔
      Discounted (CGRowArithmetic.cF t) :=
  price_iff_of (CGRowArithmetic.row_F t).1 (CGNotShield.not_shield_F t)
    (CGRowArithmetic.row_F t).2.2.2.2.2.1
    (CGRowArithmetic.row_F t).2.2.2.2.2.2 (weight_buyer _)

theorem price_iff_G (t : ℕ) :
    weight (CGRowArithmetic.cG t) <
        weight (CGRowArithmetic.buyer (CGRowArithmetic.wG t)) ↔
      Discounted (CGRowArithmetic.cG t) :=
  price_iff_of (CGRowArithmetic.row_G t).1 (CGNotShield.not_shield_G t)
    (CGRowArithmetic.row_G t).2.2.2.2.2.1
    (CGRowArithmetic.row_G t).2.2.2.2.2.2 (weight_buyer _)

/-- Sufficiency packaged: not-Paid on any C-G row gives the strict
Batch price comparison for that row's helper. -/
theorem cheaper_of_not_paid_C (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high fee)
      (CGWholeClassMergers.hC t)) :
    weight (CGRowArithmetic.cC t) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wC t)) :=
  (price_iff_C t).2 (CGTerminal.discounted_C t unpaid)

theorem cheaper_of_not_paid_D (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high fee)
      (CGWholeClassMergers.hD t)) :
    weight (CGRowArithmetic.cD t) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wD t)) :=
  (price_iff_D t).2 (CGTerminal.discounted_D t unpaid)

theorem cheaper_of_not_paid_E (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high fee)
      (CGWholeClassMergers.hE t)) :
    weight (CGRowArithmetic.cE t) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wE t)) :=
  (price_iff_E t).2 (CGTerminal.discounted_E t unpaid)

theorem cheaper_of_not_paid_F (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high fee)
      (CGWholeClassMergers.hF t)) :
    weight (CGRowArithmetic.cF t) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wF t)) :=
  (price_iff_F t).2 (CGTerminal.discounted_F t unpaid)

theorem cheaper_of_not_paid_G (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high fee)
      (CGWholeClassMergers.hG t)) :
    weight (CGRowArithmetic.cG t) <
      weight (CGRowArithmetic.buyer (CGRowArithmetic.wG t)) :=
  (price_iff_G t).2 (CGTerminal.discounted_G t unpaid)

#print axioms price_iff_C
#print axioms price_iff_G
#print axioms cheaper_of_not_paid_C
#print axioms cheaper_of_not_paid_G

end CollatzConjecture.CGPriceIff
