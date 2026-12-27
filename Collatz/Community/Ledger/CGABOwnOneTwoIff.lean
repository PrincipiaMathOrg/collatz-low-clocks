import Collatz.Community.Ledger.CGPaidClassTwoIff
import Collatz.Community.Ledger.CGSevenRowPriceIff
import Collatz.Community.Ledger.CGSevenRowWitness

/-! OwnOne on rows A/B and the resulting two-iff collapse for the
conditional discount test (notes n-2d3dd0019b, n-43c0fecfba).
`OwnOne c` is `c % 576 = 82` together with
`c % 147456 ≠ 65170`; on rows A/B the residues are constantly
`21394` and `35218`, so `OwnOne` holds there just as on rows C-G.
Hence a witness-shaped owner of an A/B helper exists exactly when
the helper is `Discounted`, quotient uniqueness there is exactly
not-`Discounted` (equivalently not strictly cheaper than the
buyer), and under quotient uniqueness the two iff statements hold
on A/B with all three sides false, the unpaid-row witness being
excluded by the `w % 6561` residue. Whether quotient uniqueness
itself holds on A/B, the necessity projection over all 71 forms,
and the unconditional full two iff statements remain open; no
claim that an unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGABOwnOneTwoIff
open Row314BatchPointed (Discounted weight)
open CGTerminalWitnessUnique (WitnessOwner)
open CGWitnessQuotientUnique (QuotientUnique)

/-- Row A helpers satisfy `OwnOne`: phase `82` mod `576` and
residue `21394 ≠ 65170` mod `147456`. -/
theorem own_one_A (t : ℕ) :
    Row314OwnTwoLift.OwnOne (CGSixRowPriceIff.cA t) := by
  refine ⟨(CGSixRowPriceIff.row_A t).1, ?_⟩
  have e : CGSixRowPriceIff.cA t =
      21394 + 147456 *
        (19143535277697101213 + 224381014647131602944 * t) := by
    unfold CGSixRowPriceIff.cA CGSixRowPriceIff.wA
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

/-- Row B helpers satisfy `OwnOne`: phase `82` mod `576` and
residue `35218 ≠ 65170` mod `147456`. -/
theorem own_one_B (t : ℕ) :
    Row314OwnTwoLift.OwnOne (CGSixRowPriceIff.cB t) := by
  refine ⟨(CGSixRowPriceIff.row_B t).1, ?_⟩
  have e : CGSixRowPriceIff.cB t =
      35218 + 147456 *
        (4443800218563318454 + 14774058577588912128 * t) := by
    unfold CGSixRowPriceIff.cB CGSixRowPriceIff.wB
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

/-- A witness-shaped owner of a row A helper exists exactly when
the helper is `Discounted`. -/
theorem exists_witnessOwner_A_iff_discounted (t : ℕ) :
    (∃ h, WitnessOwner h (CGSixRowPriceIff.cA t)) ↔
      Discounted (CGSixRowPriceIff.cA t) :=
  ⟨fun ⟨h, hw⟩ =>
      CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.2
        ⟨own_one_A t, h, hw⟩,
    fun disc =>
      (CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.1
        disc).2⟩

/-- A witness-shaped owner of a row B helper exists exactly when
the helper is `Discounted`. -/
theorem exists_witnessOwner_B_iff_discounted (t : ℕ) :
    (∃ h, WitnessOwner h (CGSixRowPriceIff.cB t)) ↔
      Discounted (CGSixRowPriceIff.cB t) :=
  ⟨fun ⟨h, hw⟩ =>
      CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.2
        ⟨own_one_B t, h, hw⟩,
    fun disc =>
      (CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.1
        disc).2⟩

/-- On row A, quotient uniqueness is exactly not-`Discounted`. -/
theorem quotientUnique_A_iff_not_discounted (t : ℕ) :
    QuotientUnique (CGSixRowPriceIff.cA t) ↔
      ¬ Discounted (CGSixRowPriceIff.cA t) := by
  constructor
  · intro quot disc
    obtain ⟨h, hw⟩ := (exists_witnessOwner_A_iff_discounted t).2 disc
    exact (CGPaidClassUnique.quotientUnique_A_iff_no_witness t).1
      quot h hw
  · intro ndisc
    refine (CGPaidClassUnique.quotientUnique_A_iff_no_witness t).2
      (fun h hw => ndisc ?_)
    exact (exists_witnessOwner_A_iff_discounted t).1 ⟨h, hw⟩

/-- On row B, quotient uniqueness is exactly not-`Discounted`. -/
theorem quotientUnique_B_iff_not_discounted (t : ℕ) :
    QuotientUnique (CGSixRowPriceIff.cB t) ↔
      ¬ Discounted (CGSixRowPriceIff.cB t) := by
  constructor
  · intro quot disc
    obtain ⟨h, hw⟩ := (exists_witnessOwner_B_iff_discounted t).2 disc
    exact (CGPaidClassUnique.quotientUnique_B_iff_no_witness t).1
      quot h hw
  · intro ndisc
    refine (CGPaidClassUnique.quotientUnique_B_iff_no_witness t).2
      (fun h hw => ndisc ?_)
    exact (exists_witnessOwner_B_iff_discounted t).1 ⟨h, hw⟩

/-- On row A, quotient uniqueness is exactly the helper not being
strictly cheaper than its buyer. -/
theorem quotientUnique_A_iff_not_cheaper (t : ℕ) :
    QuotientUnique (CGSixRowPriceIff.cA t) ↔
      ¬ weight (CGSixRowPriceIff.cA t) <
        weight (CGRowArithmetic.buyer (CGSixRowPriceIff.wA t)) :=
  (quotientUnique_A_iff_not_discounted t).trans
    (not_congr (CGSevenRowPriceIff.price_iff_A t).symm)

/-- On row B, quotient uniqueness is exactly the helper not being
strictly cheaper than its buyer. -/
theorem quotientUnique_B_iff_not_cheaper (t : ℕ) :
    QuotientUnique (CGSixRowPriceIff.cB t) ↔
      ¬ weight (CGSixRowPriceIff.cB t) <
        weight (CGRowArithmetic.buyer (CGSixRowPriceIff.wB t)) :=
  (quotientUnique_B_iff_not_discounted t).trans
    (not_congr (CGSixRowPriceIff.price_iff_B t).symm)

/-- Under quotient uniqueness at a row A helper, the two iff
statements hold there and all three sides are false. -/
theorem two_iff_A_of_quotientUnique (t : ℕ)
    (quot : QuotientUnique (CGSixRowPriceIff.cA t)) :
    (weight (CGSixRowPriceIff.cA t) <
        weight (CGRowArithmetic.buyer (CGSixRowPriceIff.wA t)) ↔
      Discounted (CGSixRowPriceIff.cA t)) ∧
    (Discounted (CGSixRowPriceIff.cA t) ↔
      CGWitnessSufficiency.UnpaidRow (CGSixRowPriceIff.cA t)
        (CGSixRowPriceIff.wA t)) ∧
    (weight (CGSixRowPriceIff.cA t) <
        weight (CGRowArithmetic.buyer (CGSixRowPriceIff.wA t)) ↔
      CGWitnessSufficiency.UnpaidRow (CGSixRowPriceIff.cA t)
        (CGSixRowPriceIff.wA t)) ∧
    ¬ weight (CGSixRowPriceIff.cA t) <
      weight (CGRowArithmetic.buyer (CGSixRowPriceIff.wA t)) ∧
    ¬ Discounted (CGSixRowPriceIff.cA t) ∧
    ¬ CGWitnessSufficiency.UnpaidRow (CGSixRowPriceIff.cA t)
      (CGSixRowPriceIff.wA t) := by
  have ndisc := (quotientUnique_A_iff_not_discounted t).1 quot
  have ncheap := (quotientUnique_A_iff_not_cheaper t).1 quot
  have nunpaid : ¬ CGWitnessSufficiency.UnpaidRow
      (CGSixRowPriceIff.cA t) (CGSixRowPriceIff.wA t) :=
    CGSevenRowWitness.not_unpaidRow_of_w_mod_A
      (CGSevenRowWitness.wA_mod t)
  exact ⟨CGSevenRowPriceIff.price_iff_A t,
    ⟨fun disc => absurd disc ndisc,
      fun unpaid => absurd unpaid nunpaid⟩,
    ⟨fun cheap => absurd cheap ncheap,
      fun unpaid => absurd unpaid nunpaid⟩,
    ncheap, ndisc, nunpaid⟩

/-- Under quotient uniqueness at a row B helper, the two iff
statements hold there and all three sides are false. -/
theorem two_iff_B_of_quotientUnique (t : ℕ)
    (quot : QuotientUnique (CGSixRowPriceIff.cB t)) :
    (weight (CGSixRowPriceIff.cB t) <
        weight (CGRowArithmetic.buyer (CGSixRowPriceIff.wB t)) ↔
      Discounted (CGSixRowPriceIff.cB t)) ∧
    (Discounted (CGSixRowPriceIff.cB t) ↔
      CGWitnessSufficiency.UnpaidRow (CGSixRowPriceIff.cB t)
        (CGSixRowPriceIff.wB t)) ∧
    (weight (CGSixRowPriceIff.cB t) <
        weight (CGRowArithmetic.buyer (CGSixRowPriceIff.wB t)) ↔
      CGWitnessSufficiency.UnpaidRow (CGSixRowPriceIff.cB t)
        (CGSixRowPriceIff.wB t)) ∧
    ¬ weight (CGSixRowPriceIff.cB t) <
      weight (CGRowArithmetic.buyer (CGSixRowPriceIff.wB t)) ∧
    ¬ Discounted (CGSixRowPriceIff.cB t) ∧
    ¬ CGWitnessSufficiency.UnpaidRow (CGSixRowPriceIff.cB t)
      (CGSixRowPriceIff.wB t) := by
  have ndisc := (quotientUnique_B_iff_not_discounted t).1 quot
  have ncheap := (quotientUnique_B_iff_not_cheaper t).1 quot
  have nunpaid : ¬ CGWitnessSufficiency.UnpaidRow
      (CGSixRowPriceIff.cB t) (CGSixRowPriceIff.wB t) :=
    CGSevenRowWitness.not_unpaidRow_of_w_mod_B
      (CGSevenRowWitness.wB_mod t)
  exact ⟨CGSixRowPriceIff.price_iff_B t,
    ⟨fun disc => absurd disc ndisc,
      fun unpaid => absurd unpaid nunpaid⟩,
    ⟨fun cheap => absurd cheap ncheap,
      fun unpaid => absurd unpaid nunpaid⟩,
    ncheap, ndisc, nunpaid⟩

#print axioms own_one_A
#print axioms own_one_B
#print axioms exists_witnessOwner_A_iff_discounted
#print axioms quotientUnique_A_iff_not_discounted
#print axioms quotientUnique_B_iff_not_cheaper
#print axioms two_iff_A_of_quotientUnique
#print axioms two_iff_B_of_quotientUnique

end CollatzConjecture.CGABOwnOneTwoIff
