import Collatz.Community.Ledger.CGABTerminal

/-! Seven-row terminal assembly for the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba). Terminal now holds on every row
A-G (`CGABTerminal.terminal_A/B`, `CGTerminal.terminal_C-G`), packaged
over a `SevenRow` match. Necessity within the seven rows is proved
under an explicit terminal-owner uniqueness hypothesis: if every
terminal owner of `c` equals the matching row owner, then
`Discounted c` forces an unpaid C-G witness (rows A/B are impossible,
their owners being Paid at the stock, while a Discounted residual
owner is not Paid). Hence, under that hypothesis, both restricted
iff statements hold on `SevenRow`: strict Batch price comparison iff
Discounted iff unpaid-row witness. The uniqueness hypothesis itself,
the necessity projection over all 71 forms, and the full two iff
statements remain open; no claim that an unpaid-row witness is
satisfiable. -/
namespace CollatzConjecture.CGSevenRowTerminal
open Row314BatchPointed (Discounted weight)

/-- Terminal on the matching row, for any seven-row match. -/
theorem terminal_of_sevenRow {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) :
    (∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t ∧
      Row314CostedPointed.terminal (ABWholeClassMergers.hA t) c) ∨
    (∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t ∧
      Row314CostedPointed.terminal (ABWholeClassMergers.hB t) c) ∨
    (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
      Row314CostedPointed.terminal (CGWholeClassMergers.hC t) c) ∨
    (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
      Row314CostedPointed.terminal (CGWholeClassMergers.hD t) c) ∨
    (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
      Row314CostedPointed.terminal (CGWholeClassMergers.hE t) c) ∨
    (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
      Row314CostedPointed.terminal (CGWholeClassMergers.hF t) c) ∨
    (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
      Row314CostedPointed.terminal (CGWholeClassMergers.hG t) c) := by
  rcases hit with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ |
    ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · exact Or.inl ⟨t, rfl, rfl, CGABTerminal.terminal_A t⟩
  · exact Or.inr (Or.inl ⟨t, rfl, rfl, CGABTerminal.terminal_B t⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, rfl, rfl, CGTerminal.terminal_C t⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨t, rfl, rfl, CGTerminal.terminal_D t⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨t, rfl, rfl, CGTerminal.terminal_E t⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨t, rfl, rfl, CGTerminal.terminal_F t⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨t, rfl, rfl, CGTerminal.terminal_G t⟩)))))

/-- Explicit terminal-owner uniqueness for a seven-row helper: every
terminal owner of `c` equals the owner of whichever row matches. -/
def TerminalOwnerUnique (c : ℕ) : Prop :=
  (∀ h t, Row314CostedPointed.terminal h c →
    c = CGSixRowPriceIff.cA t → h = ABWholeClassMergers.hA t) ∧
  (∀ h t, Row314CostedPointed.terminal h c →
    c = CGSixRowPriceIff.cB t → h = ABWholeClassMergers.hB t) ∧
  (∀ h t, Row314CostedPointed.terminal h c →
    c = CGRowArithmetic.cC t → h = CGWholeClassMergers.hC t) ∧
  (∀ h t, Row314CostedPointed.terminal h c →
    c = CGRowArithmetic.cD t → h = CGWholeClassMergers.hD t) ∧
  (∀ h t, Row314CostedPointed.terminal h c →
    c = CGRowArithmetic.cE t → h = CGWholeClassMergers.hE t) ∧
  (∀ h t, Row314CostedPointed.terminal h c →
    c = CGRowArithmetic.cF t → h = CGWholeClassMergers.hF t) ∧
  (∀ h t, Row314CostedPointed.terminal h c →
    c = CGRowArithmetic.cG t → h = CGWholeClassMergers.hG t)

/-- Conditional necessity on the seven rows: Discounted plus
terminal-owner uniqueness gives an unpaid C-G witness. Rows A/B are
excluded since their owners are Paid at the stock. -/
theorem unpaidRow_of_discounted_sevenRow_of_unique {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (disc : Discounted c)
    (uniq : TerminalOwnerUnique c) :
    CGWitnessSufficiency.UnpaidRow c w := by
  obtain ⟨-, h, -, residual, -, term, -⟩ :=
    CGSevenRowWitness.discounted_witness disc
  have unpaid_h : ¬ Row314CommonRank.Paid
      CGWitnessSufficiency.stock h :=
    CGSevenRowWitness.not_paid_of_residual residual
  rcases hit with ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ |
    ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩
  · have heq := uniq.1 h t term hc; subst heq
    exact absurd (CGSixRowPriceIff.paid_A_stock t) unpaid_h
  · have heq := uniq.2.1 h t term hc; subst heq
    exact absurd (CGSixRowPriceIff.paid_B_stock t) unpaid_h
  · have heq := uniq.2.2.1 h t term hc; subst heq
    exact Or.inl ⟨t, hc, hw, unpaid_h⟩
  · have heq := uniq.2.2.2.1 h t term hc; subst heq
    exact Or.inr (Or.inl ⟨t, hc, hw, unpaid_h⟩)
  · have heq := uniq.2.2.2.2.1 h t term hc; subst heq
    exact Or.inr (Or.inr (Or.inl ⟨t, hc, hw, unpaid_h⟩))
  · have heq := uniq.2.2.2.2.2.1 h t term hc; subst heq
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hc, hw, unpaid_h⟩)))
  · have heq := uniq.2.2.2.2.2.2 h t term hc; subst heq
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, hc, hw, unpaid_h⟩)))

/-- Restricted second iff on the seven rows, under terminal-owner
uniqueness: Discounted iff unpaid-row witness. -/
theorem discounted_iff_unpaidRow_of_sevenRow_of_unique {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w)
    (uniq : TerminalOwnerUnique c) :
    Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w :=
  ⟨fun disc => unpaidRow_of_discounted_sevenRow_of_unique hit disc uniq,
    CGWitnessSufficiency.discounted_of_unpaidRow⟩

/-- Both restricted iff statements packaged, under terminal-owner
uniqueness: strict price comparison iff Discounted iff unpaid witness. -/
theorem price_discounted_unpaid_of_sevenRow_of_unique {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w)
    (uniq : TerminalOwnerUnique c) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔ Discounted c) ∧
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
    (weight c < weight (CGRowArithmetic.buyer w) ↔
      CGWitnessSufficiency.UnpaidRow c w) :=
  ⟨CGSevenRowPriceIff.price_iff_of_sevenRow hit,
    discounted_iff_unpaidRow_of_sevenRow_of_unique hit uniq,
    (CGSevenRowPriceIff.price_iff_of_sevenRow hit).trans
      (discounted_iff_unpaidRow_of_sevenRow_of_unique hit uniq)⟩

/-- Contrapositive form: under uniqueness, if all matching C-G owners
are Paid then a seven-row helper is not Discounted and not cheaper. -/
theorem not_discounted_of_paid_sevenRow_of_unique {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w)
    (uniq : TerminalOwnerUnique c)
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
    ¬ Discounted c ∧
      ¬ weight c < weight (CGRowArithmetic.buyer w) := by
  have not_unpaid : ¬ CGWitnessSufficiency.UnpaidRow c w :=
    CGSevenRowAssembly.not_unpaidRow_of_paid paidC paidD paidE paidF paidG
  have not_disc : ¬ Discounted c := fun disc =>
    not_unpaid (unpaidRow_of_discounted_sevenRow_of_unique hit disc uniq)
  exact ⟨not_disc, fun cheap => not_disc
    ((CGSevenRowPriceIff.price_iff_of_sevenRow hit).1 cheap)⟩

#print axioms terminal_of_sevenRow
#print axioms unpaidRow_of_discounted_sevenRow_of_unique
#print axioms discounted_iff_unpaidRow_of_sevenRow_of_unique
#print axioms price_discounted_unpaid_of_sevenRow_of_unique
#print axioms not_discounted_of_paid_sevenRow_of_unique

end CollatzConjecture.CGSevenRowTerminal
