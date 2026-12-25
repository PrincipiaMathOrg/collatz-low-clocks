import Collatz.Community.Ledger.CGSixRowPriceIff

/-! Seven-row (A-G) price test for the 71 pure binary-slope helper
forms (notes n-2d3dd0019b, n-43c0fecfba). `CGSixRowPriceIff` left
row A out: its not-Shield certificate at modulus
127401984 = 2^19 * 3^5 fails (three CompanionBooks match its
residue). The row A progression has t-step 2^61 * 3^15, so it is
constant modulo any 2^a * 3^b with a <= 61, b <= 15; at the larger
modulus 8153726976 = 2^25 * 3^5 every gate in every CompanionBook
mismatches the row A residue modulo gcd slope modulus, by kernel
decide, excluding Foot and hence Shield on row A. With the row A
arithmetic already in `CGSixRowPriceIff.row_A`, `CGPriceIff.price_iff_of`
gives the price test on A, and hence for any `(c, w)` matching
`SevenRow` (rows A-G) the strict Batch price comparison
`weight c < weight (buyer w)` holds iff `Discounted c`: the first
iff of the part, restricted to rows A-G. The necessity projection
(every Discounted 71-form matches an unpaid C-G row) and hence the
full two iff statements over all 71 forms remain open; no claim
that an unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGSevenRowPriceIff
open Row314BatchPointed (Discounted weight)
open ThreeHeightSixGateCertificates (Gate)
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

/-- Modulus certificate predicate at a general modulus: the residue
`r` mismatches the gate constant modulo `gcd slope M`. -/
def avoidsMod (M r : ℕ) (g : Gate) : Bool :=
  decide (r % Nat.gcd g.form.slope M ≠
    g.form.constant % Nat.gcd g.form.slope M)

private theorem avoidsMod_eq (M r : ℕ) (g : Gate) :
    avoidsMod M r g =
      decide (r % Nat.gcd g.form.slope M ≠
        g.form.constant % Nat.gcd g.form.slope M) := rfl

private theorem not_foot_of_mod {M b r : ℕ}
    (ok : ∀ gs : List Gate, Row314FootRank.CompanionBook gs →
      gs.all (avoidsMod M r) = true)
    (hb : b % M = r) : ¬ Row314FootRank.Foot b := by
  rintro ⟨gs, book, g, mem, hit⟩
  have hall := List.all_eq_true.1 (ok gs book) g mem
  rw [avoidsMod_eq] at hall
  rw [decide_eq_true_eq] at hall
  set d := Nat.gcd g.form.slope M with hd
  have hdvd_slope : d ∣ g.form.slope := Nat.gcd_dvd_left _ _
  have hdvd_mod : d ∣ M := Nat.gcd_dvd_right _ _
  have left : b % d = g.form.constant % d := by
    have h := congrArg (fun x : ℕ => x % d) hit
    rwa [Nat.mod_mod_of_dvd b hdvd_slope,
      Nat.mod_mod_of_dvd g.form.constant hdvd_slope] at h
  have right : b % d = r % d := by
    have h := congrArg (fun x : ℕ => x % d) hb
    rwa [Nat.mod_mod_of_dvd b hdvd_mod] at h
  exact hall (right.symm.trans left)

private theorem not_shield_of_mod {M b r : ℕ}
    (ok : ∀ gs : List Gate, Row314FootRank.CompanionBook gs →
      gs.all (avoidsMod M r) = true)
    (hb : b % M = r) :
    ¬ Row314TwoFamilyIndependentFootprints.Shield b := by
  intro h
  exact not_foot_of_mod ok hb
    (Row314RebookedFootprints.shield_foot
      (Row314TwoFamilyIndependentFootprints.previous_shield h))

/-- Row A certificate at modulus 2^25 * 3^5: every CompanionBook
gate avoids the row A residue 7761662866. -/
theorem companion_ok_A {gs : List Gate}
    (h : Row314FootRank.CompanionBook gs) :
    gs.all (avoidsMod 8153726976 7761662866) = true := by
  cases h <;> decide +kernel

theorem cA_mod (t : ℕ) :
    CGSixRowPriceIff.cA t % 8153726976 = 7761662866 := by
  have e : CGSixRowPriceIff.cA t =
      7761662866 + 8153726976 * (346201086474556 + 4057816381784064 * t) := by
    show 2290970644338283410 + 2 ^ 61 * CGSixRowPriceIff.wA t = _
    show 2290970644338283410 + 2 ^ 61 * (1224206 + 14348907 * t) = _
    ring
  rw [e, Nat.add_mul_mod_self_left]

theorem not_shield_A (t : ℕ) :
    ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGSixRowPriceIff.cA t) :=
  not_shield_of_mod (fun gs book => companion_ok_A book) (cA_mod t)

theorem price_iff_A (t : ℕ) :
    weight (CGSixRowPriceIff.cA t) <
        weight (CGRowArithmetic.buyer (CGSixRowPriceIff.wA t)) ↔
      Discounted (CGSixRowPriceIff.cA t) :=
  CGPriceIff.price_iff_of (CGSixRowPriceIff.row_A t).1 (not_shield_A t)
    (CGSixRowPriceIff.row_A t).2.1 (CGSixRowPriceIff.row_A t).2.2
    (CGPriceIff.weight_buyer _)

/-- Matching one of the seven rows A-G of n-2d3dd0019b. -/
def SevenRow (c w : ℕ) : Prop :=
  (∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t) ∨
  CGSixRowPriceIff.SixRow c w

/-- First iff of the part, restricted to the seven rows A-G:
strict Batch price comparison iff Discounted. -/
theorem price_iff_of_sevenRow {c w : ℕ} (hit : SevenRow c w) :
    weight c < weight (CGRowArithmetic.buyer w) ↔ Discounted c := by
  rcases hit with ⟨t, rfl, rfl⟩ | hit
  · exact price_iff_A t
  · exact CGSixRowPriceIff.price_iff_of_sixRow hit

/-- An unpaid C-G witness in particular matches a seven row, so
both directions of the restricted first iff apply to it. -/
theorem sevenRow_of_unpaidRow {c w : ℕ}
    (hit : CGWitnessSufficiency.UnpaidRow c w) : SevenRow c w :=
  Or.inr (CGSixRowPriceIff.sixRow_of_unpaidRow hit)

theorem sevenRow_of_sixRow {c w : ℕ}
    (hit : CGSixRowPriceIff.SixRow c w) : SevenRow c w :=
  Or.inr hit

#print axioms companion_ok_A
#print axioms not_shield_A
#print axioms price_iff_A
#print axioms price_iff_of_sevenRow
#print axioms sevenRow_of_unpaidRow

end CollatzConjecture.CGSevenRowPriceIff
