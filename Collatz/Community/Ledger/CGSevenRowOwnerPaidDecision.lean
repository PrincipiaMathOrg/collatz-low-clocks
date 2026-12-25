import Collatz.Community.Ledger.CGSevenRowOwnerPaid

/-! Row-owner Paid decision criteria for the conditional discount
test (notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowOwnerPaid`.  Once every matching row owner is Paid,
there is no unpaid-row witness, so a discount (equivalently strict
cheapness) is exactly an alien witness owner, and each single iff
statement against the unpaid-row existential holds exactly under
quotient uniqueness.  Unconditionally on a seven-row helper, no
discount is exactly row-owner Paid together with quotient
uniqueness.  Whether quotient uniqueness holds, whether an
unpaid-row or alien witness is satisfiable, the necessity
projection over all 71 forms, and the unconditional full two iff
statements remain open. -/
namespace CollatzConjecture.CGSevenRowOwnerPaidDecision
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)
open CGSevenRowOwnerPaid (RowOwnerPaid)

/-- With row-owner Paid, Discounted is exactly an alien owner. -/
theorem discounted_iff_alien_of_rowOwnerPaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (paid : RowOwnerPaid c w) :
    Discounted c ↔ ∃ h, AlienWitnessOwner h c w := by
  have nunpaid : ¬ CGWitnessSufficiency.UnpaidRow c w :=
    CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1 paid
  constructor
  · intro disc
    exact ((CGAlienWitnessCharacterization.discounted_iff_unpaidRow_or_alienWitnessOwner
      hit).1 disc).resolve_left nunpaid
  · rintro ⟨h, alien⟩
    exact CGAlienWitnessCharacterization.discounted_of_alienWitnessOwner
      hit alien

/-- With row-owner Paid, strict cheapness is exactly an alien
owner. -/
theorem cheaper_iff_alien_of_rowOwnerPaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (paid : RowOwnerPaid c w) :
    weight c < weight (CGRowArithmetic.buyer w) ↔
      ∃ h, AlienWitnessOwner h c w :=
  (CGSevenRowPriceIff.price_iff_of_sevenRow hit).trans
    (discounted_iff_alien_of_rowOwnerPaid hit paid)

/-- No discount is exactly row-owner Paid with quotient
uniqueness. -/
theorem not_discounted_iff_rowOwnerPaid_and_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ Discounted c ↔ RowOwnerPaid c w ∧ QuotientUnique c := by
  rw [CGSevenRowRegimeClassification.not_discounted_iff_quotientUnique_and_not_unpaidRow
    hit]
  constructor
  · rintro ⟨quot, nunpaid⟩
    exact ⟨CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.2
      nunpaid, quot⟩
  · rintro ⟨paid, quot⟩
    exact ⟨quot,
      CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1 paid⟩

/-- No strict cheapness is exactly row-owner Paid with quotient
uniqueness. -/
theorem not_cheaper_iff_rowOwnerPaid_and_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ weight c < weight (CGRowArithmetic.buyer w) ↔
      RowOwnerPaid c w ∧ QuotientUnique c := by
  rw [CGSevenRowRegimeClassification.not_cheaper_iff_quotientUnique_and_not_unpaidRow
    hit]
  constructor
  · rintro ⟨quot, nunpaid⟩
    exact ⟨CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.2
      nunpaid, quot⟩
  · rintro ⟨paid, quot⟩
    exact ⟨quot,
      CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1 paid⟩

/-- With row-owner Paid, the Discounted single iff holds exactly
under quotient uniqueness. -/
theorem discounted_single_iff_iff_quotientUnique_of_rowOwnerPaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (paid : RowOwnerPaid c w) :
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ↔
      QuotientUnique c := by
  have nunpaid : ¬ CGWitnessSufficiency.UnpaidRow c w :=
    CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1 paid
  constructor
  · intro hiff
    have ndisc : ¬ Discounted c :=
      fun disc => nunpaid (hiff.1 disc)
    exact ((not_discounted_iff_rowOwnerPaid_and_quotientUnique
      hit).1 ndisc).2
  · intro quot
    have ndisc : ¬ Discounted c :=
      (not_discounted_iff_rowOwnerPaid_and_quotientUnique hit).2
        ⟨paid, quot⟩
    exact ⟨fun disc => absurd disc ndisc,
      fun unpaid => absurd unpaid nunpaid⟩

/-- With row-owner Paid, the cheaper single iff holds exactly
under quotient uniqueness. -/
theorem cheaper_single_iff_iff_quotientUnique_of_rowOwnerPaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (paid : RowOwnerPaid c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      QuotientUnique c := by
  have nunpaid : ¬ CGWitnessSufficiency.UnpaidRow c w :=
    CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1 paid
  constructor
  · intro hiff
    have ncheap : ¬ weight c < weight (CGRowArithmetic.buyer w) :=
      fun cheap => nunpaid (hiff.1 cheap)
    exact ((not_cheaper_iff_rowOwnerPaid_and_quotientUnique
      hit).1 ncheap).2
  · intro quot
    have ncheap : ¬ weight c < weight (CGRowArithmetic.buyer w) :=
      (not_cheaper_iff_rowOwnerPaid_and_quotientUnique hit).2
        ⟨paid, quot⟩
    exact ⟨fun cheap => absurd cheap ncheap,
      fun unpaid => absurd unpaid nunpaid⟩

#print axioms discounted_iff_alien_of_rowOwnerPaid
#print axioms cheaper_iff_alien_of_rowOwnerPaid
#print axioms not_discounted_iff_rowOwnerPaid_and_quotientUnique
#print axioms not_cheaper_iff_rowOwnerPaid_and_quotientUnique
#print axioms discounted_single_iff_iff_quotientUnique_of_rowOwnerPaid
#print axioms cheaper_single_iff_iff_quotientUnique_of_rowOwnerPaid

end CollatzConjecture.CGSevenRowOwnerPaidDecision
