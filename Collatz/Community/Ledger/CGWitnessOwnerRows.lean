import Collatz.Community.Ledger.CGTerminalWitnessUnique

/-! Row-owner membership in `WitnessOwner` for the conditional
discount test (notes n-2d3dd0019b, n-43c0fecfba). On rows C-G the
matching row owner itself is a witness-shaped owner exactly when it
is not Paid at the original stock: Guard, Residual from not-Paid,
`h % 8 = 7`, terminal and the stock cost bound are all landed. On
rows A/B the matching owner is always Paid, while a Residual owner
is not, so it is never a witness-shaped owner; consequently the
A/B clauses of `WitnessOwnerUnique` at `cA t` / `cB t` are each
equivalent to there being no witness-shaped owner at all. Also
`Discounted c` is exactly `OwnOne c` plus a witness-shaped owner.
Whether `WitnessOwnerUnique` itself holds, the necessity projection
over all 71 forms, and the full two iff statements remain open; no
claim that an unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGWitnessOwnerRows
open Row314BatchPointed (Discounted)
open CGTerminalWitnessUnique (WitnessOwner WitnessOwnerUnique)

/-- `Discounted` unpacked as `OwnOne` plus a witness-shaped owner. -/
theorem discounted_iff_ownOne_witnessOwner {c : ℕ} :
    Discounted c ↔ Row314OwnTwoLift.OwnOne c ∧
      ∃ h, WitnessOwner h c := by
  constructor
  · intro disc
    obtain ⟨own, h, guard, residual, hmod, term, bound⟩ :=
      CGSevenRowWitness.discounted_witness disc
    exact ⟨own, h, guard, residual, hmod, term, bound⟩
  · rintro ⟨own, h, guard, residual, hmod, term, bound⟩
    exact ⟨own, h, guard, residual, hmod, term, bound⟩

/-- Row A owner is never witness-shaped: it is Paid, a Residual
owner is not. -/
theorem not_witnessOwner_A (t : ℕ) :
    ¬ WitnessOwner (ABWholeClassMergers.hA t)
      (CGSixRowPriceIff.cA t) := by
  intro hw
  exact CGSevenRowWitness.not_paid_of_residual hw.2.1
    (CGSixRowPriceIff.paid_A_stock t)

/-- Row B owner is never witness-shaped. -/
theorem not_witnessOwner_B (t : ℕ) :
    ¬ WitnessOwner (ABWholeClassMergers.hB t)
      (CGSixRowPriceIff.cB t) := by
  intro hw
  exact CGSevenRowWitness.not_paid_of_residual hw.2.1
    (CGSixRowPriceIff.paid_B_stock t)

/-- Row C owner is witness-shaped iff not Paid at the stock. -/
theorem witnessOwner_C_iff_not_paid (t : ℕ) :
    WitnessOwner (CGWholeClassMergers.hC t) (CGRowArithmetic.cC t) ↔
      ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hC t) :=
  ⟨fun hw => CGSevenRowWitness.not_paid_of_residual hw.2.1,
    fun unpaid => ⟨CGResidualArithmetic.guard_C t,
      CGNotExtra.residual_C t unpaid,
      (CGRowArithmetic.row_C t).2.2.2.1, CGTerminal.terminal_C t,
      CGNotShield.cost_C t⟩⟩

/-- Row D owner is witness-shaped iff not Paid at the stock. -/
theorem witnessOwner_D_iff_not_paid (t : ℕ) :
    WitnessOwner (CGWholeClassMergers.hD t) (CGRowArithmetic.cD t) ↔
      ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hD t) :=
  ⟨fun hw => CGSevenRowWitness.not_paid_of_residual hw.2.1,
    fun unpaid => ⟨CGResidualArithmetic.guard_D t,
      CGNotExtra.residual_D t unpaid,
      (CGRowArithmetic.row_D t).2.2.2.1, CGTerminal.terminal_D t,
      CGNotShield.cost_D t⟩⟩

/-- Row E owner is witness-shaped iff not Paid at the stock. -/
theorem witnessOwner_E_iff_not_paid (t : ℕ) :
    WitnessOwner (CGWholeClassMergers.hE t) (CGRowArithmetic.cE t) ↔
      ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hE t) :=
  ⟨fun hw => CGSevenRowWitness.not_paid_of_residual hw.2.1,
    fun unpaid => ⟨CGResidualArithmetic.guard_E t,
      CGNotExtra.residual_E t unpaid,
      (CGRowArithmetic.row_E t).2.2.2.1, CGTerminal.terminal_E t,
      CGNotShield.cost_E t⟩⟩

/-- Row F owner is witness-shaped iff not Paid at the stock. -/
theorem witnessOwner_F_iff_not_paid (t : ℕ) :
    WitnessOwner (CGWholeClassMergers.hF t) (CGRowArithmetic.cF t) ↔
      ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hF t) :=
  ⟨fun hw => CGSevenRowWitness.not_paid_of_residual hw.2.1,
    fun unpaid => ⟨CGResidualArithmetic.guard_F t,
      CGNotExtra.residual_F t unpaid,
      (CGRowArithmetic.row_F t).2.2.2.1, CGTerminal.terminal_F t,
      CGNotShield.cost_F t⟩⟩

/-- Row G owner is witness-shaped iff not Paid at the stock. -/
theorem witnessOwner_G_iff_not_paid (t : ℕ) :
    WitnessOwner (CGWholeClassMergers.hG t) (CGRowArithmetic.cG t) ↔
      ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock
        (CGWholeClassMergers.hG t) :=
  ⟨fun hw => CGSevenRowWitness.not_paid_of_residual hw.2.1,
    fun unpaid => ⟨CGResidualArithmetic.guard_G t,
      CGNotExtra.residual_G t unpaid,
      (CGRowArithmetic.row_G t).2.2.2.1, CGTerminal.terminal_G t,
      CGNotShield.cost_G t⟩⟩

/-- The row A clause of witness uniqueness at `cA t` is equivalent
to there being no witness-shaped owner of `cA t` at all, since the
row A owner itself is not one. -/
theorem unique_clause_A_iff_no_witness (t : ℕ) :
    (∀ h t', WitnessOwner h (CGSixRowPriceIff.cA t) →
      CGSixRowPriceIff.cA t = CGSixRowPriceIff.cA t' →
      h = ABWholeClassMergers.hA t') ↔
      ∀ h, ¬ WitnessOwner h (CGSixRowPriceIff.cA t) := by
  constructor
  · intro clause h hw
    have heq := clause h t hw rfl
    rw [heq] at hw
    exact not_witnessOwner_A t hw
  · intro none h _ hw _
    exact absurd hw (none h)

/-- The row B clause of witness uniqueness at `cB t` is equivalent
to there being no witness-shaped owner of `cB t` at all. -/
theorem unique_clause_B_iff_no_witness (t : ℕ) :
    (∀ h t', WitnessOwner h (CGSixRowPriceIff.cB t) →
      CGSixRowPriceIff.cB t = CGSixRowPriceIff.cB t' →
      h = ABWholeClassMergers.hB t') ↔
      ∀ h, ¬ WitnessOwner h (CGSixRowPriceIff.cB t) := by
  constructor
  · intro clause h hw
    have heq := clause h t hw rfl
    rw [heq] at hw
    exact not_witnessOwner_B t hw
  · intro none h _ hw _
    exact absurd hw (none h)

/-- Under full witness uniqueness at `cA t`, `cA t` has no
witness-shaped owner, hence is not Discounted. -/
theorem not_discounted_cA_of_unique (t : ℕ)
    (uniq : WitnessOwnerUnique (CGSixRowPriceIff.cA t)) :
    ¬ Discounted (CGSixRowPriceIff.cA t) := by
  intro disc
  obtain ⟨-, h, hw⟩ := discounted_iff_ownOne_witnessOwner.1 disc
  exact (unique_clause_A_iff_no_witness t).1 uniq.1 h hw

/-- Under full witness uniqueness at `cB t`, `cB t` is not
Discounted. -/
theorem not_discounted_cB_of_unique (t : ℕ)
    (uniq : WitnessOwnerUnique (CGSixRowPriceIff.cB t)) :
    ¬ Discounted (CGSixRowPriceIff.cB t) := by
  intro disc
  obtain ⟨-, h, hw⟩ := discounted_iff_ownOne_witnessOwner.1 disc
  exact (unique_clause_B_iff_no_witness t).1 uniq.2.1 h hw

#print axioms discounted_iff_ownOne_witnessOwner
#print axioms not_witnessOwner_A
#print axioms witnessOwner_C_iff_not_paid
#print axioms witnessOwner_G_iff_not_paid
#print axioms unique_clause_A_iff_no_witness
#print axioms not_discounted_cA_of_unique

end CollatzConjecture.CGWitnessOwnerRows
