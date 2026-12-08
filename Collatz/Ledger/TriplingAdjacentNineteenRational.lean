import Collatz.Ledger.TriplingRationalSignedReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 320000

private theorem adjacentNineteen_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A rational comparison whose two references land at zero and minus one
connects the scaled lower label to the corresponding negative phase. -/
theorem triplingAgreement_of_zeroMinusOneRationalLift {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b k c M S A L R E : ℕ}
    (hk : 0 < k) (hc : 0 < c) (hm : 2 ≤ M) (h9 : c % 9 = 1) (hprice : W c < W b)
    (hshape : 3 ^ M * c + A = 2 ^ S * k) (hL : L ≤ S) (hR : R ≤ S)
    (hlandL : (shortcutRationalNumeratorStep ((3 : ℤ) ^ M))^[L] (-(A : ℤ)) = 0)
    (hoddsL : shortcutRationalOddCount ((3 : ℤ) ^ M) L (-(A : ℤ)) = M)
    (hlandR : (shortcutRationalNumeratorStep ((3 : ℤ) ^ (M - 2)))^[R]
      (-((A : ℤ) + 3 ^ (M - 2))) = -(3 ^ (M - 2)))
    (hoddsR : shortcutRationalOddCount ((3 : ℤ) ^ (M - 2)) R
      (-((A : ℤ) + 3 ^ (M - 2))) = M - 2 + E)
    (hbelow : TriplingAgreementBelowWith W P b) : P k ↔ P (3 ^ (S - R + E) * k - 1) := by
  have hLiftL : (3 : ℤ) ^ M * (c : ℤ) + A = 2 ^ (L + (S - L)) * (k : ℤ) := by
    rw [Nat.add_sub_of_le hL]
    exact_mod_cast hshape
  have hLeftInt := shortcutRational_lift_to_integer (z := 0) (e := 0) hLiftL
    (by simpa only [mul_zero] using hlandL) (by simpa only [Nat.add_zero] using hoddsL)
  have hLeftNat : shortcutStep^[L] c = 2 ^ (S - L) * k := by
    simp only [pow_zero, one_mul, zero_add] at hLeftInt
    exact_mod_cast hLeftInt
  have hpow : (3 : ℤ) ^ M = 9 * 3 ^ (M - 2) := by
    conv_lhs => rw [show M = 2 + (M - 2) by omega, pow_add]
    rfl
  have hraw : (3 : ℤ) ^ M * (c : ℤ) + A = 2 ^ S * (k : ℤ) := by exact_mod_cast hshape
  have hLiftR : (3 : ℤ) ^ (M - 2) * ((9 * c - 1 : ℕ) : ℤ) + ((A : ℤ) + 3 ^ (M - 2)) =
      2 ^ (R + (S - R)) * (k : ℤ) := by
    rw [Nat.add_sub_of_le hR, Nat.cast_sub (show 1 ≤ 9 * c by omega)]
    push_cast
    rw [hpow] at hraw
    calc
      _ = 9 * (3 : ℤ) ^ (M - 2) * (c : ℤ) + A := by ring
      _ = _ := hraw
  have hRightInt := shortcutRational_lift_to_integer (z := -1) hLiftR
    (by simpa only [mul_neg, mul_one] using hlandR) hoddsR
  have htpos : 1 ≤ (2 : ℕ) ^ (S - R) * (3 ^ E * k) := Nat.succ_le_of_lt (by positivity)
  have hRightNat : shortcutStep^[R] (9 * c - 1) = 2 ^ (S - R) * (3 ^ E * k) - 1 := by
    have he : ((2 ^ (S - R) * (3 ^ E * k) - 1 : ℕ) : ℤ) = -1 + 2 ^ (S - R) * (3 ^ E * (k : ℤ)) := by
      rw [Nat.cast_sub htpos]
      push_cast
      ring
    exact_mod_cast hRightInt.trans he.symm
  have hodd := adaptive_odd_shift (S - R) (3 ^ E * k) (by positivity)
  rw [show 3 ^ (S - R) * (3 ^ E * k) = 3 ^ (S - R + E) * k by rw [pow_add]; ring] at hodd
  have hleft := (adjacentNineteen_label hp hLeftNat).trans
    (adjacentNineteen_label hp (shortcutFork_halvings (S - L) k))
  have hright := (adjacentNineteen_label hp hRightNat).trans (adjacentNineteen_label hp hodd)
  exact hleft.symm.trans ((hbelow c hc h9 hprice).trans hright)

private theorem adjacentNineteenOdd_labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k : ℕ} (hk : 0 < k) (h : P k ↔ P (3 * k - 1)) : P (2 * k - 1) ↔ P (2 * k) := by
  have hl := adjacentNineteen_label hp (adaptive_odd_shift 1 k hk)
  have hr := adjacentNineteen_label hp (shortcutFork_halvings 1 k)
  simpa only [pow_one] using hl.trans (h.symm.trans hr.symm)

/-- The offset `-65/81` gives the odd adjacent pair at the forced residue
without a lower bound on binary precision. -/
theorem triplingAgreement_of_adjacentOddEightyOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b k c : ℕ} (hk : 0 < k) (hc : 0 < c)
    (h9 : c % 9 = 1) (hprice : W c < W b) (hshape : 81 * c + 65 = 128 * k)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * k - 1) ↔ P (2 * k) := by
  have h := triplingAgreement_of_zeroMinusOneRationalLift hp
    (M := 4) (S := 7) (A := 65) (L := 4) (R := 6) (E := 0)
    hk hc (by decide) h9 hprice hshape (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hbelow
  exact adjacentNineteenOdd_labels hp hk h

/-- The odd zero-contraction terminal of the charged clock-four phase-two
profile uses the admissible comparison at `(3b+1)/4`. -/
theorem triplingAgreement_of_adjacentNineteenClockFourOdd {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b a : ℕ} (ha : Odd a) (hres : a % 2187 = 343) (hshape : 256 * a = 243 * b + 85)
    (hcharged : 1048576 * b ≤ W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P a ↔ P (a + 1) := by
  let j := a / 4374
  have hform : a = 343 + 4374 * j := by
    have := Nat.odd_iff.mp ha
    dsimp only [j]
    omega
  let k := 172 + 2187 * j
  let c := 271 + 3456 * j
  have hk : 0 < k := by dsimp only [k]; omega
  have hc : 0 < c := by dsimp only [c]; omega
  have h9 : c % 9 = 1 := by dsimp only [c]; omega
  have hfrac : 81 * c + 65 = 128 * k := by dsimp only [c, k]; omega
  have hcb : c < b := by
    have he : 4 * c = 3 * b + 1 := by dsimp only [c]; omega
    dsimp only [c] at hc
    omega
  have hprice : W c < W b := (hW.2.1 c).trans_lt
    ((Nat.mul_lt_mul_of_pos_left hcb (by decide)).trans_le hcharged)
  have h := triplingAgreement_of_adjacentOddEightyOne hp hk hc h9 hprice hfrac hbelow
  rw [show 2 * k - 1 = a by dsimp only [k]; omega, show 2 * k = a + 1 by dsimp only [k]; omega] at h
  exact h

/-- The offset `-1/81` uses the same rational denominator to join the even
adjacent pair. The upper reference reaches zero. -/
theorem triplingAgreement_of_adjacentEvenEightyOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b k c : ℕ} (hc : 0 < c)
    (h9 : c % 9 = 1) (hprice : W c < W b) (hshape : 81 * c + 1 = 128 * k)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * k) ↔ P (2 * k + 1) := by
  have hl : (3 : ℤ) ^ 4 * (c : ℤ) + 1 = 2 ^ (6 + 1) * (k : ℤ) := by exact_mod_cast hshape
  have hrN : 9 * (9 * c - 1) + 10 = 128 * k := by omega
  have hr : (3 : ℤ) ^ 2 * ((9 * c - 1 : ℕ) : ℤ) + 10 = 2 ^ (3 + 4) * (k : ℤ) := by
    exact_mod_cast hrN
  have hlift := shortcutRational_lift_to_integer (M := 4) (k := 6) (H := 1)
    (A := 1) (z := 1) (e := 0) hl (by decide) (by decide)
  have hrift := shortcutRational_lift_to_integer (M := 2) (k := 3) (H := 4)
    (A := 10) (z := 0) (e := 0) hr (by decide) (by decide)
  have hLeft : shortcutStep^[6] c = 2 * k + 1 := by
    norm_num at hlift
    exact_mod_cast (show (shortcutStep^[6] c : ℤ) = 2 * (k : ℤ) + 1 from
      hlift.trans (add_comm _ _))
  have hRight : shortcutStep^[3] (9 * c - 1) = 16 * k := by norm_num at hrift; exact_mod_cast hrift
  have hhalf : shortcutStep^[1] (2 * k) = k := by
    simpa only [pow_one] using (shortcutFork_halvings 1 k)
  have hstart := adjacentNineteen_label hp hhalf
  have hQ := (adjacentNineteen_label hp hRight).trans
    (adjacentNineteen_label hp (show shortcutStep^[4] (16 * k) = k from shortcutFork_halvings 4 k))
  exact hstart.trans (hQ.symm.trans ((hbelow c hc h9 hprice).symm.trans (adjacentNineteen_label hp hLeft)))

/-- The clock-four phase-two zero-contraction adjacent terminal closes at
both parities under the original full-cap charge. -/
theorem triplingAgreement_of_adjacentNineteenClockFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b a : ℕ} (hres : a % 2187 = 343) (hshape : 256 * a = 243 * b + 85)
    (hcharged : 1048576 * b ≤ W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P a ↔ P (a + 1) := by
  by_cases ha : Odd a
  · exact triplingAgreement_of_adjacentNineteenClockFourOdd hp hW ha hres hshape hcharged hbelow
  · let j := a / 4374
    have hform : a = 2530 + 4374 * j := by
      rw [Nat.odd_iff] at ha
      dsimp only [j]
      omega
    let k := 1265 + 2187 * j
    let c := 1999 + 3456 * j
    have hc : 0 < c := by dsimp only [c]; omega
    have h9 : c % 9 = 1 := by dsimp only [c]; omega
    have hfrac : 81 * c + 1 = 128 * k := by dsimp only [c, k]; omega
    have hcb : c < b := by
      have he : 4 * c = 3 * b + 1 := by dsimp only [c]; omega
      dsimp only [c] at hc
      omega
    have hprice : W c < W b := (hW.2.1 c).trans_lt
      ((Nat.mul_lt_mul_of_pos_left hcb (by decide)).trans_le hcharged)
    have h := triplingAgreement_of_adjacentEvenEightyOne hp hc h9 hprice hfrac hbelow
    rw [show 2 * k = a by dsimp only [k]; omega] at h
    exact h

/-- The first-contraction odd residue can use the cheaper, free neighboring
negative phase whenever its exact terminal parity permits it. -/
theorem triplingAgreement_of_adjacentOddTwentySevenFree {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b k c h t : ℕ} (hh : 1 ≤ h) (ht : 0 < t)
    (hk : k = 2 ^ h * t) (hphase : (3 ^ h * t) % 4 = 3)
    (hc : 0 < c) (h9 : c % 9 = 1) (hprice : W c < W b) (hshape : 27 * c + 23 = 32 * k)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * k - 1) ↔ P (2 * k) := by
  let u := 2 ^ (h - 1) * t
  have hku : k = 2 * u := by
    dsimp only [u]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hh]
    exact hk
  have hupos : 0 < u := by dsimp only [u]; positivity
  have hkpos : 0 < k := by omega
  have hfrac : 27 * c + 23 = 64 * u := by omega
  have he := triplingAgreement_of_zeroMinusOneRationalLift hp
    (M := 3) (S := 6) (A := 23) (L := 4) (R := 6) (E := 1)
    hupos hc (by decide) h9 hprice hfrac (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hbelow
  have hphaseLow : P (k - 1) ↔ P (3 ^ h * t - 1) := by
    rw [hk]
    exact adjacentNineteen_label hp (adaptive_odd_shift h t ht)
  have hphaseHigh : P (3 * k - 1) ↔ P (3 * (3 ^ h * t) - 1) := by
    rw [hk, show 3 * (2 ^ h * t) = 2 ^ h * (3 * t) by ring,
      show 3 * (3 ^ h * t) = 3 ^ h * (3 * t) by ring]
    exact adjacentNineteen_label hp (adaptive_odd_shift h (3 * t) (by positivity))
  have hfree := hphaseLow.trans ((adaptive_free_phase hp hphase).trans hphaseHigh.symm)
  have hleft : P (k - 1) ↔ P k := by
    rw [hku]
    exact adjacentNineteenOdd_labels hp hupos he
  exact adjacentNineteenOdd_labels hp hkpos (hleft.symm.trans hfree)

#print axioms triplingAgreement_of_zeroMinusOneRationalLift
#print axioms triplingAgreement_of_adjacentOddEightyOne
#print axioms triplingAgreement_of_adjacentNineteenClockFourOdd
#print axioms triplingAgreement_of_adjacentEvenEightyOne
#print axioms triplingAgreement_of_adjacentNineteenClockFour
#print axioms triplingAgreement_of_adjacentOddTwentySevenFree

end CollatzConjecture
