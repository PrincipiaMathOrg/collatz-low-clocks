import Collatz.Ledger.TriplingRationalFiveCycle

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

private theorem obstructionTailLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- An admissible rational-cycle helper can match two arbitrary landings
once both phase indices and its strict price are established. -/
theorem triplingRationalFive_agreement_of_matchedMixer {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (m : TriplingRationalFiveMixer)
    {b c K p t x y i j q r : ℕ}
    (hc : 5 * c = m.anchor + 2 ^ K * (3 ^ p * t)) (hp2 : 2 ≤ p)
    (hL : m.leftClock ≤ K) (hR : m.rightClock ≤ K)
    (hx : 5 * x = 1 + 2 ^ i * (3 ^ q * t)) (hy : 5 * y = 1 + 2 ^ j * (3 ^ r * t))
    (hi : i + 3 * q = K - m.leftClock + 3 * (p + m.leftOdds))
    (hj : j + 3 * r = K - m.rightClock + 3 * (p + 2 + m.rightOdds))
    (hprice : W c < W b) (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P y := by
  obtain ⟨x', y', hx', hy', hcompare⟩ :=
    triplingRationalFive_paidMixer hp m hc hp2 hL hR hprice hbelow
  exact (triplingRationalFive_samePhase hp hx hx' hi).trans
    (hcompare.trans (triplingRationalFive_samePhase hp hy hy' hj).symm)

private def obstructionTailMixer : TriplingRationalFiveMixer :=
  ⟨3524, 23, 7, 50, 22, by decide, by decide, by decide, by decide, by decide⟩

private theorem obstructionTail_mixerValue {H y t : ℕ} (hH : 97 ≤ H)
    (hy : 5 * y = 1797 + 2 ^ H * t) :
    ∃ c : ℕ, 5 * c = 3524 + 2 ^ (H - 47) * (3 ^ 16 * t) := by
  let X := 3524 + 2 ^ (H - 47) * (3 ^ 16 * t)
  have hpow : 2 ^ 47 * 2 ^ (H - 47) = (2 : ℕ) ^ H := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hform : 2 ^ 47 * X = 2 ^ 47 * 3524 + 3 ^ 16 * (2 ^ H * t) := calc
    _ = 2 ^ 47 * 3524 + 3 ^ 16 * ((2 ^ 47 * 2 ^ (H - 47)) * t) := by dsimp [X]; ring
    _ = _ := by rw [hpow]
  have hmod : (2 ^ H * t) % 5 = 3 := by
    have h := congrArg (· % 5) hy
    rw [Nat.mul_mod, Nat.add_mod] at h
    norm_num at h
    omega
  have hdiv : 5 ∣ 2 ^ 47 * X := by
    rw [Nat.dvd_iff_mod_eq_zero, hform, Nat.add_mod, Nat.mul_mod (3 ^ 16), hmod]
    decide
  have hd : 5 ∣ X := (show Nat.Coprime 5 (2 ^ 47) by decide).dvd_of_dvd_mul_left hdiv
  obtain ⟨c, hc⟩ := hd
  exact ⟨c, hc.symm⟩

private theorem obstructionTail_numericBudget {b y V : ℕ}
    (hb : 16 * y ≤ 27 * b + 20) (hy : 5 * y = 1797 + V) :
    16 * V ≤ 135 * b := by
  omega

private theorem obstructionTail_mixerCoefficient {X c : ℕ} (hpos : 0 < X)
    (hc : 5 * c = 3524 + 43046721 * X) :
    135 * (1048576 * c) < 2251799813685248 * X := by
  have hsmall : 3524 ≤ 3524 * X := Nat.le_mul_of_pos_right 3524 hpos
  have hcBound : 5 * c ≤ (3524 + 43046721) * X := by
    rw [hc, Nat.add_mul]
    exact Nat.add_le_add_right hsmall _
  calc
    _ = (27 * 1048576) * (5 * c) := by ring
    _ ≤ (27 * 1048576) * ((3524 + 43046721) * X) := Nat.mul_le_mul_left _ hcBound
    _ = (27 * 1048576 * (3524 + 43046721)) * X := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (by norm_num) hpos

private theorem obstructionTail_mixerPrice {H b c y t : ℕ} (hH : 97 ≤ H) (ht : 0 < t)
    (hb : 16 * y ≤ 27 * b + 20) (hy : 5 * y = 1797 + 2 ^ H * t)
    (hc : 5 * c = 3524 + 2 ^ (H - 47) * (3 ^ 16 * t)) :
    1048576 * c < b := by
  let X := 2 ^ (H - 47) * t
  have hZ : 2 ^ 47 * X = (2 : ℕ) ^ H * t := by
    dsimp only [X]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (show 47 ≤ H by omega)]
  have hpos : 0 < X := Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) _) ht
  have hc' : 5 * c = 3524 + 43046721 * X := by
    rw [hc]
    dsimp only [X]
    norm_num
    ring
  have hlt : 135 * (1048576 * c) < 135 * b := calc
    _ < 2251799813685248 * X := obstructionTail_mixerCoefficient hpos hc'
    _ = (16 * (2 : ℕ) ^ 47) * X :=
      congrArg (· * X) (show (2251799813685248 : ℕ) = 16 * 2 ^ 47 by norm_num)
    _ = 16 * (2 ^ H * t) := by rw [mul_assoc, hZ]
    _ ≤ 135 * b := obstructionTail_numericBudget hb hy
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- A denominator-five cylinder joins the shifted pair even where its
fixed-clock affine chart on the larger progression is unavailable. -/
theorem triplingAgreement_of_mixedFifths {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b y H t : ℕ} (hH : 97 ≤ H) (ht : 0 < t)
    (hb : 16 * y ≤ 27 * b + 20) (hy : 5 * y = 1797 + 2 ^ H * t)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P y ↔ P (3 * y - 4) := by
  have hpos : 4 ≤ 3 * y := by
    have h0 : 1797 ≤ 5 * y := by omega
    omega
  have hx : (5 : ℤ) * (y : ℤ) = 1797 + 2 ^ (22 + (H - 22)) * (t : ℤ) := by
    rw [Nat.add_sub_of_le (by omega)]
    exact_mod_cast hy
  have hz : (5 : ℤ) * ((3 * y - 4 : ℕ) : ℤ) =
      5371 + 2 ^ (49 + (H - 49)) * ((3 * t : ℕ) : ℤ) := by
    rw [Nat.cast_sub hpos, Nat.add_sub_of_le (by omega)]
    push_cast
    have he : (5 : ℤ) * (y : ℤ) = 1797 + 2 ^ H * (t : ℤ) := by exact_mod_cast hy
    linarith
  have hx' : 5 * shortcutStep^[22] y = 1 + 2 ^ (H - 22) * (3 ^ 7 * t) := by
    exact_mod_cast shortcutRational_lift_numerator (by decide : (5 : ℤ) % 2 = 1)
      hx (z := 1) (e := 7) (by decide) (by decide)
  have hz' : 5 * shortcutStep^[49] (3 * y - 4) = 1 + 2 ^ (H - 49) * (3 ^ 24 * t) := by
    have he := shortcutRational_lift_numerator (by decide : (5 : ℤ) % 2 = 1)
      hz (z := 1) (e := 23) (by decide) (by decide)
    rw [show (3 : ℤ) ^ 23 * ↑(3 * t) = 3 ^ 24 * (t : ℤ) by push_cast; ring] at he
    exact_mod_cast he
  obtain ⟨c, hc⟩ := obstructionTail_mixerValue hH hy
  have hprice : W c < W b :=
    (hW.2.1 c).trans_lt ((obstructionTail_mixerPrice hH ht hb hy hc).trans_le
      ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hr := triplingRationalFive_agreement_of_matchedMixer hp obstructionTailMixer hc (by decide : 2 ≤ 16)
    (by dsimp [obstructionTailMixer]; omega) (by dsimp [obstructionTailMixer]; omega)
    hx' hz' (by dsimp [obstructionTailMixer]; omega) (by dsimp [obstructionTailMixer]; omega) hprice hbelow
  exact (obstructionTailLabel hp 22 y).trans (hr.trans (obstructionTailLabel hp 49 (3 * y - 4)).symm)

/-- The clock-two normalization supplies the raw allowance by equality. -/
theorem triplingClockTwo_obstructionPair_of_fifths {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b y H t : ℕ} (hH : 97 ≤ H) (ht : 0 < t)
    (hb : 27 * b + 20 = 16 * y) (hy : 5 * y = 1797 + 2 ^ H * t)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P y ↔ P (3 * y - 4) :=
  triplingAgreement_of_mixedFifths hp hW hH ht hb.ge hy hbelow

private theorem obstructionTail_unit {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) (k : ℕ) :
    W (370 + 62208 * k) ≤ 370 + 62208 * k := by
  let c := 370 + 62208 * k
  have h32 : c % 32 = 18 := by dsimp [c]; omega
  have h81 : c % 81 = 46 := by dsimp [c]; omega
  have avoid {n a m : ℕ} (hm : m ∣ n) (h : c % m ≠ a % m) : c % n ≠ a := by
    intro he
    apply h
    rw [← Nat.mod_mod_of_dvd c hm, he]
  have binary {n a : ℕ} (hm : 32 ∣ n) (h : a % 32 ≠ 18) : c % n ≠ a :=
    avoid hm (by rw [h32]; exact h.symm)
  have ternary {n a : ℕ} (hm : 81 ∣ n) (h : a % 81 ≠ 46) : c % n ≠ a :=
    avoid hm (by rw [h81]; exact h.symm)
  exact hW.2.2 c (by
    simp only [extendedTriplingWeight, binary (by decide : 32 ∣ 1099511627776) (by decide : 0 % 32 ≠ 18),
      binary (by decide : 32 ∣ 1099511627776) (by decide : 1099511627768 % 32 ≠ 18),
      binary (by decide : 32 ∣ 1099511627776) (by decide : 1099511627775 % 32 ≠ 18),
      binary (by decide : 32 ∣ 1099511627776) (by decide : 1099511627759 % 32 ≠ 18),
      binary (by decide : 32 ∣ 8192) (by decide : 2031 % 32 ≠ 18),
      avoid (by decide : 16 ∣ 16) (by dsimp [c]; omega : c % 16 ≠ 1 % 16),
      ternary (by decide : 81 ∣ 4782969) (by decide : 1 % 81 ≠ 46),
      ternary (by decide : 81 ∣ 4782969) (by decide : 4782952 % 81 ≠ 46), ite_false, one_mul])
    (Or.inl (by dsimp [c]; omega)) (binary (by decide) (by decide))

def TriplingClockTwoObstructionFifthsCovered (b : ℕ) : Prop :=
  ∃ k : ℕ, b = 1972 + 331776 * k ∧ 2 ^ 97 ∣ 14848 + 2799360 * k

theorem triplingAgreement_of_clockTwoObstructionFifthsCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockTwoObstructionFifthsCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨k, rfl, t, ht⟩ := h
  let b := 1972 + 331776 * k
  let c := 370 + 62208 * k
  let y := 3329 + 559872 * k
  have ht0 : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at ht
    omega
  have hleft : shortcutStep^[4] b = c := by
    rw [show b = 1972 + 2 ^ 4 * (20736 * k) by dsimp [b]; ring, shortcutIterate_add_pow,
      show shortcutStep^[4] 1972 = 370 by decide, show shortcutSlope 4 1972 = 3 by decide]
    dsimp [c]
    ring
  have hright : shortcutStep^[4] (9 * b - 1) = 3 * y - 4 := by
    rw [show 9 * b - 1 = 17747 + 2 ^ 4 * (186624 * k) by dsimp [b]; omega, shortcutIterate_add_pow,
      show shortcutStep^[4] 17747 = 9983 by decide, show shortcutSlope 4 17747 = 9 by decide]
    dsimp [y]
    omega
  have hprice : W c < W b :=
    (obstructionTail_unit hW k).trans_lt ((show c < b by dsimp [c, b]; omega).trans_le
      ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hpay := hbelow c (by dsimp [c]; omega) (by dsimp [c]; omega) hprice
  have he : 9 * c - 1 = y := by
    change 9 * (370 + 62208 * k) - 1 = 3329 + 559872 * k
    clear * - k
    omega
  rw [he] at hpay
  have hbudget : 27 * b + 20 = 16 * y := by dsimp [b, y]; ring
  have hshape : 5 * y = 1797 + 2 ^ 97 * t := calc
    _ = 1797 + (14848 + 2799360 * k) := by dsimp [y]; ring
    _ = _ := by rw [ht]
  have hpair := triplingClockTwo_obstructionPair_of_fifths hp hW (show 97 ≤ 97 by decide) ht0
    hbudget hshape hbelow
  have hL := obstructionTailLabel hp 4 b
  have hR := obstructionTailLabel hp 4 (9 * b - 1)
  rw [hleft] at hL
  rw [hright] at hR
  exact hL.trans (hpay.trans (hpair.trans hR.symm))

#print axioms triplingRationalFive_agreement_of_matchedMixer
#print axioms triplingAgreement_of_mixedFifths
#print axioms triplingClockTwo_obstructionPair_of_fifths
#print axioms triplingAgreement_of_clockTwoObstructionFifthsCovered

end CollatzConjecture
