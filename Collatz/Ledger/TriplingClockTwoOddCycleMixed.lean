import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingClockTwoThreeMixedContract
import Collatz.Ledger.TriplingRationalFiveCycle

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

private theorem clockTwoOddCycle_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Each full replay at the reference −91 uses eleven dyadic digits
and puts seven ternary factors into the cofactor. -/
theorem triplingClockTwoOddCycle_replay {q H x t : ℕ}
    (hshape : (x : ℤ) = -91 + 2 ^ (11 * q + H) * (t : ℤ)) :
    (shortcutStep^[11 * q] x : ℤ) = -91 + 2 ^ H * (3 ^ (7 * q) * (t : ℤ)) := by
  induction q generalizing x t with
  | zero => simpa using hshape
  | succ q ih =>
    have hx : (1 : ℤ) * (x : ℤ) = -91 + 2 ^ (11 + (11 * q + H)) * (t : ℤ) := by
      simpa only [one_mul, show 11 + (11 * q + H) = 11 * (q + 1) + H by omega] using hshape
    have hfirst := shortcutRational_lift_numerator (D := 1) (k := 11) (e := 7) (z := -91)
      (by decide) hx (by decide) (by decide)
    have hnext : (shortcutStep^[11] x : ℤ) = -91 + 2 ^ (11 * q + H) * ((3 ^ 7 * t : ℕ) : ℤ) := by
      simpa only [one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hfirst
    rw [show 11 * (q + 1) = 11 * q + 11 by omega, iterate_add_apply, ih hnext]
    push_cast
    rw [show 7 * (q + 1) = 7 * q + 7 by omega, pow_add]
    ring

private theorem clockTwoOddCycle_rawLabels {a : ℕ} (ha : 0 < a) :
    shortcutStep^[4] (32 * a - 6) = 6 * a - 1 ∧
      shortcutStep^[4] (9 * (32 * a - 6) - 1) = 486 * a - 91 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a by omega)
  rw [hn]
  constructor
  · rw [show 32 * (1 + n) - 6 = 26 + 2 ^ 4 * (2 * n) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[4] 26 = 5 by decide,
      show shortcutSlope 4 26 = 3 by decide]
    omega
  · rw [show 9 * (32 * (1 + n) - 6) - 1 = 233 + 2 ^ 4 * (18 * n) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[4] 233 = 395 by decide,
      show shortcutSlope 4 233 = 27 by decide]
    omega

private theorem clockTwoOddCycle_paid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {a : ℕ} (ha : a % 243 = 221) (hbelow : TriplingAgreementBelowWith W P (32 * a - 6)) :
    P (6 * a - 1) ↔ P (288 * a - 91) := by
  let k := a / 243
  have hA : a = 221 + 243 * k := by dsimp only [k]; omega
  let c := 4708 + 5184 * k
  have hlight : W c ≤ c :=
    TriplingAffineRoute.light_sound hW (c := (4708, 5184)) (by decide) k
  have hc9 : c % 9 = 1 := by dsimp only [c]; omega
  have hraw : c < 32 * a - 6 := by rw [hA]; dsimp only [c]; omega
  have hRank := (extendedTriplingWeight_ge (32 * a - 6)).trans (hW.1 _)
  have hpay := hbelow c (by dsimp only [c]; positivity) hc9 (hlight.trans_lt (hraw.trans_le hRank))
  have hL : shortcutStep^[5] c = 6 * a - 1 := by
    rw [hA, show c = 4708 + 2 ^ 5 * (162 * k) by dsimp only [c]; norm_num; ring,
      shortcutIterate_add_pow, show shortcutStep^[5] 4708 = 1325 by decide,
      show shortcutSlope 5 4708 = 9 by decide]
    omega
  have hR : shortcutStep^[1] (9 * c - 1) = 288 * a - 91 := by
    rw [hA, show 9 * c - 1 = 42371 + 2 ^ 1 * (23328 * k) by dsimp only [c]; norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[1] 42371 = 63557 by decide,
      show shortcutSlope 1 42371 = 3 by decide]
    omega
  exact (clockTwoOddCycle_label hp hL).symm.trans (hpay.trans (clockTwoOddCycle_label hp hR))

private theorem clockTwoOddCycle_liftToMixed {q t a z : ℕ} (ht : 0 < t)
    (ha : a = 2 ^ (11 * q + 5) * t) (hnum : 16 * z + 37 = 3 ^ 8 * (3 ^ (7 * q) * t))
    (hmod : (3 ^ (7 * q) * t) % 16 = 5) :
    shortcutStep^[14 + 11 * q] (288 * a - 91) = 3 * z - 4 ∧
      shortcutStep^[10 + 11 * q] (486 * a - 91) = z := by
  let u := 3 ^ (7 * q) * t
  have hu : 0 < u := by dsimp only [u]; positivity
  have haPos : 0 < a := by rw [ha]; positivity
  have hshapeL : ((288 * a - 91 : ℕ) : ℤ) = -91 + 2 ^ (11 * q + 10) * ((9 * t : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega), ha]
    push_cast
    rw [show 11 * q + 10 = (11 * q + 5) + 5 by omega, pow_add (2 : ℤ) (11 * q + 5) 5]
    ring
  have hshapeR : ((486 * a - 91 : ℕ) : ℤ) = -91 + 2 ^ (11 * q + 6) * ((243 * t : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega), ha]
    push_cast
    rw [show 11 * q + 6 = (11 * q + 5) + 1 by omega, pow_add (2 : ℤ) (11 * q + 5) 1]
    ring
  have hcycleL : shortcutStep^[11 * q] (288 * a - 91) = 2 ^ 10 * (9 * u) - 91 := by
    have hc : (shortcutStep^[11 * q] (288 * a - 91) : ℤ) = ((2 ^ 10 * (9 * u) - 91 : ℕ) : ℤ) := by
      rw [triplingClockTwoOddCycle_replay hshapeL, Nat.cast_sub (by norm_num; omega)]
      dsimp only [u]
      push_cast
      ring
    exact_mod_cast hc
  have hcycleR : shortcutStep^[11 * q] (486 * a - 91) = 2 ^ 6 * (243 * u) - 91 := by
    have hc : (shortcutStep^[11 * q] (486 * a - 91) : ℤ) = ((2 ^ 6 * (243 * u) - 91 : ℕ) : ℤ) := by
      rw [triplingClockTwoOddCycle_replay hshapeR, Nat.cast_sub (by norm_num; omega)]
      dsimp only [u]
      push_cast
      ring
    exact_mod_cast hc
  let k := u / 16
  have huform : u = 5 + 16 * k := by change u % 16 = 5 at hmod; dsimp only [k]; omega
  change 16 * z + 37 = 3 ^ 8 * u at hnum
  have hz : z = 2048 + 6561 * k := by norm_num at hnum; omega
  constructor
  · rw [iterate_add_apply, hcycleL, huform,
      show 2 ^ 10 * (9 * (5 + 16 * k)) - 91 = 45989 + 2 ^ 14 * (9 * k) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[14] 45989 = 6140 by decide,
      show shortcutSlope 14 45989 = 2187 by decide, hz]
    omega
  · rw [iterate_add_apply, hcycleR, huform,
      show 2 ^ 6 * (243 * (5 + 16 * k)) - 91 = 77669 + 2 ^ 10 * (243 * k) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[10] 77669 = 2048 by decide,
      show shortcutSlope 10 77669 = 27 by decide, hz]
    omega

/-- One positive fold per negative period suffices to keep the terminal
within the original numerical budget. -/
theorem triplingClockTwoOddCycle_mixedPrice {q t w : ℕ} (ht : 0 < t)
    (hscale : 3 ^ 8 * (3 ^ (7 * q) * t) = 69 + 16 * (4 ^ (14 + q) * w)) :
    38 * (2 + 3 ^ (14 + q) * (3 * w)) < 2 ^ (11 * q + 10) * t - 6 := by
  let m := 14 + q
  let B := 2 ^ (11 * q) * t
  have hB : 0 < B := by dsimp only [B]; positivity
  have hpow : ((3 : ℕ) ^ 8) ^ q ≤ (4 * (2 : ℕ) ^ 11) ^ q :=
    Nat.pow_le_pow_left (by decide) q
  have hbound : 114 * 3 ^ m * (3 ^ 8 * (3 ^ (7 * q) * t)) ≤ (16 * 4 ^ m) * (896 * B) := calc
    _ = (114 * 3 ^ 22) * ((3 : ℕ) ^ 8) ^ q * t := by
      dsimp only [m]
      rw [pow_add (3 : ℕ) 14 q, pow_mul (3 : ℕ) 7 q, pow_add (3 : ℕ) 14 8,
        show (3 : ℕ) ^ 8 = 3 ^ 7 * 3 by decide, mul_pow]
      ring
    _ ≤ (896 * 2 ^ 32) * (4 * (2 : ℕ) ^ 11) ^ q * t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (by decide) hpow)
    _ = _ := by
      dsimp only [m, B]
      rw [mul_pow, ← pow_mul (2 : ℕ) 11 q, pow_add (4 : ℕ) 14 q,
        show (2 : ℕ) ^ 32 = 16 * 4 ^ 14 by decide]
      ring
  have hscaled : (16 * 4 ^ m) * (114 * 3 ^ m * w) ≤ (16 * 4 ^ m) * (896 * B) := calc
    _ = (114 * 3 ^ m) * (16 * (4 ^ m * w)) := by ring
    _ ≤ (114 * 3 ^ m) * (3 ^ 8 * (3 ^ (7 * q) * t)) :=
      Nat.mul_le_mul_left _ (by
        change 16 * (4 ^ (14 + q) * w) ≤ _
        rw [hscale]
        exact Nat.le_add_left _ _)
    _ ≤ _ := hbound
  have hprice := Nat.le_of_mul_le_mul_left hscaled (by positivity)
  have hb : 2 ^ (11 * q + 10) * t = 1024 * B := by dsimp only [B]; rw [pow_add]; norm_num; ring
  rw [hb, show 38 * (2 + 3 ^ (14 + q) * (3 * w)) = 76 + 114 * 3 ^ m * w by dsimp only [m]; ring]
  clear * - hB hprice
  omega

def TriplingClockTwoOddCycleMixedCovered (b : ℕ) : Prop :=
  ∃ q t : ℕ, Odd t ∧
    (let a := 2 ^ (11 * q + 5) * t
     b = 32 * a - 6 ∧ a % 243 = 221 ∧
       2 ^ (32 + 2 * q) ∣ 3 ^ 8 * (3 ^ (7 * q) * t) - 69)

theorem triplingAgreement_of_clockTwoOddCycleMixedCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockTwoOddCycleMixedCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨q, t, ht, rfl, ha9, hdiv⟩ := h
  let a := 2 ^ (11 * q + 5) * t
  let b := 32 * a - 6
  let u := 3 ^ (7 * q) * t
  let m := 14 + q
  have htpos := ht.pos
  have hu : 0 < u := by dsimp only [u]; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨w, hw⟩ := hdiv
  have hpow : (2 : ℕ) ^ (32 + 2 * q) = 16 * 4 ^ m := by
    rw [show 32 + 2 * q = 4 + 2 * m by dsimp only [m]; omega, pow_add, pow_mul]
    rfl
  change 3 ^ 8 * u - 69 = 2 ^ (32 + 2 * q) * w at hw
  rw [hpow, mul_assoc] at hw
  have hscale : 3 ^ 8 * u = 69 + 16 * (4 ^ m * w) := by norm_num at hw ⊢; omega
  let z := 2 + 4 ^ m * w
  have hnum : 16 * z + 37 = 3 ^ 8 * u := by rw [hscale]; dsimp only [z]; ring
  have hmod : u % 16 = 5 := calc
    _ = (3 ^ 8 * u) % 16 := by
      rw [Nat.mul_mod (3 ^ 8) u 16, show (3 : ℕ) ^ 8 % 16 = 1 by decide, one_mul, Nat.mod_mod]
    _ = _ := by rw [hscale]; omega
  have hprice := triplingClockTwoOddCycle_mixedPrice htpos hscale
  have hb : b = 2 ^ (11 * q + 10) * t - 6 := by
    dsimp only [b, a]
    rw [show 11 * q + 10 = (11 * q + 5) + 5 by omega, pow_add (2 : ℕ) (11 * q + 5) 5]
    norm_num
    ring
  have hWeight : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)
  rw [← hb] at hprice
  change 38 * (2 + 3 ^ m * (3 * w)) < b at hprice
  have hterm : P (2 + 3 ^ m * w) ↔ P (2 + 3 ^ m * (3 * w)) := by
    have hle : 2 + 3 ^ m * w ≤ 2 + 3 ^ m * (3 * w) := Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by omega)) _
    have hpL := ((Nat.mul_le_mul_left 38 hle).trans_lt hprice).trans_le hWeight
    exact (TriplingInitialInterval38.initial_interval hp hW hbelow (by positivity) hpL).trans
      (TriplingInitialInterval38.initial_interval hp hW hbelow (by positivity)
        (hprice.trans_le hWeight)).symm
  have hZ : P z ↔ P (3 * z - 4) := by
    have he : 3 * z - 4 = 2 + 4 ^ m * (3 * w) := by
      dsimp only [z]
      rw [Nat.mul_add, mul_left_comm 3 (4 ^ m) w]
      omega
    rw [he]
    exact (triplingPositive_twoOffsetFold hp m w).trans
      (hterm.trans (triplingPositive_twoOffsetFold hp m (3 * w)).symm)
  obtain ⟨hsL, hsR⟩ := clockTwoOddCycle_rawLabels (a := a) ha
  have hpaid := clockTwoOddCycle_paid hp hW ha9 hbelow
  obtain ⟨hL, hR⟩ := clockTwoOddCycle_liftToMixed (q := q) (t := t) htpos rfl hnum hmod
  exact (clockTwoOddCycle_label hp hsL).trans (hpaid.trans ((clockTwoOddCycle_label hp hL).trans
    (hZ.symm.trans ((clockTwoOddCycle_label hp hR).symm.trans (clockTwoOddCycle_label hp hsR).symm))))

#print axioms triplingClockTwoOddCycle_replay
#print axioms triplingClockTwoOddCycle_mixedPrice
#print axioms triplingAgreement_of_clockTwoOddCycleMixedCovered

end CollatzConjecture
