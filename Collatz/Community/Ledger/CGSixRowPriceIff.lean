import Collatz.Community.Ledger.CGWitnessSufficiency
import Collatz.Community.Ledger.CGNotShield
import Collatz.Community.Ledger.ABWholeClassMergers

/-! Six-row (B-G) price test for the 71 pure binary-slope helper
forms (notes n-2d3dd0019b, n-43c0fecfba). Row B is an always-Paid
Keep hit; rows C-G are the five progressions of
`CGWitnessSufficiency.UnpaidRow`. For row B we verify the same
inputs `CGPriceIff.price_iff_of` needs on C-G: phase `c % 576 = 82`,
not Shield (Foot excluded by the modulus-127401984 CompanionBook
certificate, as in `CGNotShield`), and `buyer < c < 2^30 * buyer`
coefficientwise in `t`; row A arithmetic is recorded but its
not-Shield certificate at this modulus fails (three CompanionBooks
match its residue), so A is excluded here and no Shield claim for A
is made. Hence for any `(c, w)` matching `SixRow` (rows B-G), the
strict Batch price comparison `weight c < weight (buyer w)` holds
iff `Discounted c`: the first iff of the part, restricted to rows
B-G. The necessity projection (every Discounted 71-form matches an
unpaid C-G row), row A, and hence the full two iff statements over
all 71 forms remain open; no claim that an unpaid-row witness is
satisfiable. -/
namespace CollatzConjecture.CGSixRowPriceIff
open Row314BatchPointed (Discounted weight)
open ThreeHeightSixGateCertificates (Gate)
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048


private theorem buyer_eq (w : ℕ) :
    CGRowArithmetic.buyer w =
      16126576134864274 + 16231265527136256 * w := rfl

private theorem avoidsResidue_eq (r : ℕ) (g : Gate) :
    CGNotShield.avoidsResidue r g =
      decide (r % Nat.gcd g.form.slope 127401984 ≠
        g.form.constant % Nat.gcd g.form.slope 127401984) := rfl

def wA (t : ℕ) : ℕ := 1224206 + 14348907 * t
def cA (t : ℕ) : ℕ := 2290970644338283410 + 2 ^ 61 * wA t
def wB (t : ℕ) : ℕ := 17760 + 59049 * t
def cB (t : ℕ) : ℕ := 36655530309412587922 + 2 ^ 65 * wB t

theorem row_A (t : ℕ) :
    cA t % 576 = 82 ∧ CGRowArithmetic.buyer (wA t) < cA t ∧
    cA t < 2 ^ 30 * CGRowArithmetic.buyer (wA t) := by
  refine ⟨?_, ?_, ?_⟩
  · have e : cA t =
        82 + 576 * (4900745031090457910565 + 57441539749665690353664 * t) := by
      unfold cA wA
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : cA t = CGRowArithmetic.buyer (wA t) +
        (2802958709135614254208512 + 32853425976266253530038272 * t) := by
      unfold cA wA
      rw [buyer_eq]
      ring
    rw [e]
    exact Nat.lt_add_of_pos_right (by positivity)
  · have e : 2 ^ 30 * CGRowArithmetic.buyer (wA t) = cA t +
        (21335707611005821287665114180718 +
          250075425073101377526765132447744 * t) := by
      unfold cA wA
      rw [buyer_eq]
      ring
    rw [e]
    exact Nat.lt_add_of_pos_right (by positivity)

theorem row_B (t : ℕ) :
    cB t % 576 = 82 ∧ CGRowArithmetic.buyer (wB t) < cB t ∧
    cB t < 2 ^ 30 * CGRowArithmetic.buyer (wB t) := by
  refine ⟨?_, ?_, ?_⟩
  · have e : cB t =
        82 + 576 * (1137612855952209524285 + 3782158995862761504768 * t) := by
      unfold cB wB
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : cB t = CGRowArithmetic.buyer (wB t) +
        (654976721626134611217408 + 2177565141618838757965824 * t) := by
      unfold cB wB
      rw [buyer_eq]
      ring
    rw [e]
    exact Nat.lt_add_of_pos_right (by positivity)
  · have e : 2 ^ 30 * CGRowArithmetic.buyer (wB t) = cB t +
        (309541290990405240610995172974 +
          1029114933243612923519343525888 * t) := by
      unfold cB wB
      rw [buyer_eq]
      ring
    rw [e]
    exact Nat.lt_add_of_pos_right (by positivity)

private theorem not_foot_of {b r : ℕ}
    (ok : ∀ gs : List Gate, Row314FootRank.CompanionBook gs →
      gs.all (CGNotShield.avoidsResidue r) = true)
    (hb : b % 127401984 = r) : ¬ Row314FootRank.Foot b := by
  rintro ⟨gs, book, g, mem, hit⟩
  have hall := List.all_eq_true.1 (ok gs book) g mem
  rw [avoidsResidue_eq] at hall
  rw [decide_eq_true_eq] at hall
  set d := Nat.gcd g.form.slope 127401984 with hd
  have hdvd_slope : d ∣ g.form.slope := Nat.gcd_dvd_left _ _
  have hdvd_mod : d ∣ 127401984 := Nat.gcd_dvd_right _ _
  have left : b % d = g.form.constant % d := by
    have h := congrArg (fun x : ℕ => x % d) hit
    rwa [Nat.mod_mod_of_dvd b hdvd_slope,
      Nat.mod_mod_of_dvd g.form.constant hdvd_slope] at h
  have right : b % d = r % d := by
    have h := congrArg (fun x : ℕ => x % d) hb
    rwa [Nat.mod_mod_of_dvd b hdvd_mod] at h
  exact hall (right.symm.trans left)

private theorem not_shield_of {b r : ℕ}
    (ok : ∀ gs : List Gate, Row314FootRank.CompanionBook gs →
      gs.all (CGNotShield.avoidsResidue r) = true)
    (hb : b % 127401984 = r) :
    ¬ Row314TwoFamilyIndependentFootprints.Shield b := by
  intro h
  exact not_foot_of ok hb
    (Row314RebookedFootprints.shield_foot
      (Row314TwoFamilyIndependentFootprints.previous_shield h))

theorem companion_ok_B {gs : List Gate}
    (h : Row314FootRank.CompanionBook gs) :
    gs.all (CGNotShield.avoidsResidue 102369682) = true := by
  cases h <;> decide +kernel

theorem cB_mod (t : ℕ) : cB t % 127401984 = 102369682 := by
  have e : cB t =
      102369682 + 127401984 * (5143287290003840 + 17099604835172352 * t) := by
    unfold cB wB
    ring
  rw [e, Nat.add_mul_mod_self_left]

theorem not_shield_B (t : ℕ) :
    ¬ Row314TwoFamilyIndependentFootprints.Shield (cB t) :=
  not_shield_of (fun gs book => companion_ok_B book) (cB_mod t)

theorem price_iff_B (t : ℕ) :
    weight (cB t) < weight (CGRowArithmetic.buyer (wB t)) ↔
      Discounted (cB t) :=
  CGPriceIff.price_iff_of (row_B t).1 (not_shield_B t)
    (row_B t).2.1 (row_B t).2.2 (CGPriceIff.weight_buyer _)

/-- Matching one of the six rows B-G of n-2d3dd0019b. -/
def SixRow (c w : ℕ) : Prop :=
  (∃ t, c = cB t ∧ w = wB t) ∨
  (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t) ∨
  (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t) ∨
  (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t) ∨
  (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t) ∨
  (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t)

/-- First iff of the part, restricted to the six rows B-G: strict
Batch price comparison iff Discounted. -/
theorem price_iff_of_sixRow {c w : ℕ} (hit : SixRow c w) :
    weight c < weight (CGRowArithmetic.buyer w) ↔ Discounted c := by
  rcases hit with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ |
    ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · exact price_iff_B t
  · exact CGPriceIff.price_iff_C t
  · exact CGPriceIff.price_iff_D t
  · exact CGPriceIff.price_iff_E t
  · exact CGPriceIff.price_iff_F t
  · exact CGPriceIff.price_iff_G t

/-- An unpaid C-G witness in particular matches a six row, so
both directions of the restricted first iff apply to it. -/
theorem sixRow_of_unpaidRow {c w : ℕ}
    (hit : CGWitnessSufficiency.UnpaidRow c w) : SixRow c w := by
  rcases hit with ⟨t, hc, hw, -⟩ | ⟨t, hc, hw, -⟩ | ⟨t, hc, hw, -⟩ |
    ⟨t, hc, hw, -⟩ | ⟨t, hc, hw, -⟩
  · exact Or.inr (Or.inl ⟨t, hc, hw⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, hc, hw⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hc, hw⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hc, hw⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, hc, hw⟩))))

/-- Rows A and B owners are Paid at every weight, in particular at
the original stock (restated from `ABWholeClassMergers`). -/
theorem paid_A_stock (t : ℕ) :
    Row314CommonRank.Paid CGWitnessSufficiency.stock
      (ABWholeClassMergers.hA t) :=
  ABWholeClassMergers.paid_A _ t

theorem paid_B_stock (t : ℕ) :
    Row314CommonRank.Paid CGWitnessSufficiency.stock
      (ABWholeClassMergers.hB t) :=
  ABWholeClassMergers.paid_B _ t

#print axioms price_iff_B
#print axioms price_iff_of_sixRow
#print axioms sixRow_of_unpaidRow

end CollatzConjecture.CGSixRowPriceIff
