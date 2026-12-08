import Collatz.Ledger.TriplingClockTwoOddCycleMixed

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

private theorem clockTwoCycleAdjacent_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clockTwoCycleAdjacent_positiveFold {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {i : ℕ} (hi : i = 1 ∨ i = 2) (m w : ℕ) :
    P (i + 4 ^ m * w) ↔ P (i + 3 ^ m * w) := by
  rcases hi with rfl | rfl
  · cases m with
    | zero => rfl
    | succ m =>
      have hfirst : shortcutStep^[1] (1 + 4 ^ (m + 1) * w) = 2 + 4 ^ m * (6 * w) := by
        rw [show 1 + 4 ^ (m + 1) * w = 1 + 2 ^ 1 * (2 * (4 ^ m * w)) by rw [pow_succ]; ring,
          shortcutIterate_add_pow, show shortcutStep^[1] 1 = 2 by decide,
          show shortcutSlope 1 1 = 3 by decide]
        ring
      have hlast : shortcutStep^[1] (2 + 3 ^ m * (6 * w)) = 1 + 3 ^ (m + 1) * w := by
        rw [show 2 + 3 ^ m * (6 * w) = 2 ^ 1 * (1 + 3 ^ (m + 1) * w) by rw [pow_succ]; ring]
        exact shortcutFork_halvings 1 _
      exact (clockTwoCycleAdjacent_label hp hfirst).trans
        ((triplingPositive_twoOffsetFold hp m (6 * w)).trans (clockTwoCycleAdjacent_label hp hlast))
  · exact triplingPositive_twoOffsetFold hp m w

/-- Both positive references can spend the same parent's interval budget.
The two sides may use different numbers of folds. -/
theorem triplingAgreement_of_positiveCycleInterval38 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b i j m n u v : ℕ} (hi : i = 1 ∨ i = 2) (hj : j = 1 ∨ j = 2)
    (hprice : 38 * max (i + 3 ^ m * u) (j + 3 ^ n * v) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (i + 4 ^ m * u) ↔ P (j + 4 ^ n * v) := by
  have hiPos : 0 < i + 3 ^ m * u := by
    have : 0 < i := by omega
    positivity
  have hjPos : 0 < j + 3 ^ n * v := by
    have : 0 < j := by omega
    positivity
  have hL := (Nat.mul_le_mul_left 38 (le_max_left (i + 3 ^ m * u) (j + 3 ^ n * v))).trans_lt hprice
  have hR := (Nat.mul_le_mul_left 38 (le_max_right (i + 3 ^ m * u) (j + 3 ^ n * v))).trans_lt hprice
  have hOneL := TriplingInitialInterval38.initial_interval hp hW hbelow hiPos hL
  have hOneR := TriplingInitialInterval38.initial_interval hp hW hbelow hjPos hR
  exact (clockTwoCycleAdjacent_positiveFold hp hi m u).trans
    (hOneL.trans (hOneR.symm.trans (clockTwoCycleAdjacent_positiveFold hp hj n v).symm))

private theorem clockTwoCycleAdjacent_paidCoordinates {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {a : ℕ} (hAmod : a % 243 = 221) (hbelow : TriplingAgreementBelowWith W P (32 * a - 6)) :
    (P (32 * a - 6) ↔ P (288 * a - 91)) ∧
      (P (9 * (32 * a - 6) - 1) ↔ P (486 * a - 91)) := by
  let k := a / 243
  have ha : a = 221 + 243 * k := by dsimp only [k]; omega
  let c := 4708 + 5184 * k
  have hlight : W c ≤ c := TriplingAffineRoute.light_sound hW (c := (4708, 5184)) (by decide) k
  have hc9 : c % 9 = 1 := by dsimp only [c]; omega
  have hraw : c < 32 * a - 6 := by rw [ha]; dsimp only [c]; omega
  have hRank := (extendedTriplingWeight_ge (32 * a - 6)).trans (hW.1 _)
  have hpay := hbelow c (by dsimp only [c]; positivity) hc9 (hlight.trans_lt (hraw.trans_le hRank))
  have hMain : shortcutStep^[4] (32 * a - 6) = 6 * a - 1 := by
    rw [ha, show 32 * (221 + 243 * k) - 6 = 7066 + 2 ^ 4 * (486 * k) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[4] 7066 = 1325 by decide,
      show shortcutSlope 4 7066 = 3 by decide]
    omega
  have hTop : shortcutStep^[4] (9 * (32 * a - 6) - 1) = 486 * a - 91 := by
    rw [ha, show 9 * (32 * (221 + 243 * k) - 6) - 1 = 63593 + 2 ^ 4 * (4374 * k) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[4] 63593 = 107315 by decide,
      show shortcutSlope 4 63593 = 27 by decide]
    omega
  have hL : shortcutStep^[5] c = 6 * a - 1 := by
    rw [ha, show c = 4708 + 2 ^ 5 * (162 * k) by dsimp only [c]; norm_num; ring,
      shortcutIterate_add_pow, show shortcutStep^[5] 4708 = 1325 by decide,
      show shortcutSlope 5 4708 = 9 by decide]
    omega
  have hR : shortcutStep^[1] (9 * c - 1) = 288 * a - 91 := by
    rw [ha, show 9 * c - 1 = 42371 + 2 ^ 1 * (23328 * k) by dsimp only [c]; norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[1] 42371 = 63557 by decide,
      show shortcutSlope 1 42371 = 3 by decide]
    omega
  exact ⟨(clockTwoCycleAdjacent_label hp hMain).trans ((clockTwoCycleAdjacent_label hp hL).symm.trans
      (hpay.trans (clockTwoCycleAdjacent_label hp hR))), clockTwoCycleAdjacent_label hp hTop⟩

/-- The same paid pair reaches either departure coordinate with exact
ordinary clocks, independently of the terminal comparison. -/
theorem triplingClockTwoOddCycle_departures {q r a t : ℕ} (hr : 1 ≤ r) (ht : 0 < t)
    (ha : a = 2 ^ (11 * q + r - 1) * t) :
    shortcutStep^[11 * q] (288 * a - 91) = 2 ^ (r + 4) * (9 * (3 ^ (7 * q) * t)) - 91 ∧
      shortcutStep^[11 * q] (486 * a - 91) = 2 ^ r * (243 * (3 ^ (7 * q) * t)) - 91 := by
  let u := 3 ^ (7 * q) * t
  have hA : 0 < a := by rw [ha]; positivity
  have hU : 0 < u := by dsimp only [u]; positivity
  have hpL : (32 : ℕ) ≤ 2 ^ (r + 4) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 5 ≤ r + 4 by omega)
  have hpR : (2 : ℕ) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hr
  have hPosL : 91 ≤ 2 ^ (r + 4) * (9 * u) := (show 91 ≤ 32 * (9 * u) by omega).trans
    (Nat.mul_le_mul_right _ hpL)
  have hPosR : 91 ≤ 2 ^ r * (243 * u) := (show 91 ≤ 2 * (243 * u) by omega).trans
    (Nat.mul_le_mul_right _ hpR)
  have hshapeL : ((288 * a - 91 : ℕ) : ℤ) = -91 + 2 ^ (11 * q + (r + 4)) * ((9 * t : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega), ha]
    push_cast
    rw [show 11 * q + (r + 4) = (11 * q + r - 1) + 5 by omega,
      pow_add (2 : ℤ) (11 * q + r - 1) 5]
    ring
  have hshapeR : ((486 * a - 91 : ℕ) : ℤ) = -91 + 2 ^ (11 * q + r) * ((243 * t : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega), ha]
    push_cast
    conv_rhs => rw [show 11 * q + r = (11 * q + r - 1) + 1 by omega,
      pow_add (2 : ℤ) (11 * q + r - 1) 1]
    ring
  constructor
  · have he : (shortcutStep^[11 * q] (288 * a - 91) : ℤ) = ((2 ^ (r + 4) * (9 * u) - 91 : ℕ) : ℤ) := by
      rw [triplingClockTwoOddCycle_replay (q := q) (H := r + 4) hshapeL, Nat.cast_sub hPosL]
      dsimp only [u]
      push_cast
      ring
    exact_mod_cast he
  · have he : (shortcutStep^[11 * q] (486 * a - 91) : ℤ) = ((2 ^ r * (243 * u) - 91 : ℕ) : ℤ) := by
      rw [triplingClockTwoOddCycle_replay (q := q) (H := r) hshapeR, Nat.cast_sub hPosR]
      dsimp only [u]
      push_cast
      ring
    exact_mod_cast he

private theorem clockTwoCycleAdjacent_landings {u z : ℕ} (hmod : u % 16 = 11)
    (hshape : 16 * z + 41 = 3 ^ 7 * u) :
    shortcutStep^[13] (2 ^ 9 * (9 * u) - 91) = z ∧
      shortcutStep^[9] (2 ^ 5 * (243 * u) - 91) = z + 1 := by
  let k := u / 16
  have hu : u = 11 + 16 * k := by dsimp only [k]; omega
  have hz : z = 1501 + 2187 * k := by norm_num at hshape; omega
  constructor
  · rw [hu, show 2 ^ 9 * (9 * (11 + 16 * k)) - 91 = 50597 + 2 ^ 13 * (9 * k) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[13] 50597 = 1501 by decide,
      show shortcutSlope 13 50597 = 243 by decide, hz]
    omega
  · rw [hu, show 2 ^ 5 * (243 * (11 + 16 * k)) - 91 = 85445 + 2 ^ 9 * (243 * k) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[9] 85445 = 1502 by decide,
      show shortcutSlope 9 85445 = 9 by decide, hz]
    omega

def TriplingClockTwoOddCycleAdjacentCovered (b : ℕ) : Prop :=
  ∃ q t m w : ℕ, Odd t ∧
    (let a := 2 ^ (11 * q + 4) * t
     b = 32 * a - 6 ∧ a % 243 = 221 ∧
       3 ^ 7 * (3 ^ (7 * q) * t) = 57 + 16 * (4 ^ m * w) ∧
       38 * (2 + 3 ^ m * w) < b)

theorem triplingAgreement_of_clockTwoOddCycleAdjacentCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockTwoOddCycleAdjacentCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨q, t, m, w, ht, rfl, haMod, hshape, hprice⟩ := h
  let a := 2 ^ (11 * q + 4) * t
  let b := 32 * a - 6
  let u := 3 ^ (7 * q) * t
  let z := 1 + 4 ^ m * w
  change 3 ^ 7 * u = 57 + 16 * (4 ^ m * w) at hshape
  have hnum : 16 * z + 41 = 3 ^ 7 * u := by rw [hshape]; dsimp only [z]; ring
  have hmod : u % 16 = 11 := by
    have h : Nat.ModEq 16 ((3 : ℕ) ^ 7 * u) (3 ^ 7 * 11) := by
      change (3 ^ 7 * u) % 16 = (3 ^ 7 * 11) % 16
      rw [hshape]
      norm_num
    exact Nat.ModEq.cancel_left_of_coprime (by decide) h
  have hA : a = 2 ^ (11 * q + 5 - 1) * t := by dsimp only [a]; rw [show 11 * q + 5 - 1 = 11 * q + 4 by omega]
  obtain ⟨hcycleL, hcycleR⟩ := triplingClockTwoOddCycle_departures (q := q) (r := 5)
    (by decide) ht.pos hA
  obtain ⟨hL, hR⟩ := clockTwoCycleAdjacent_landings hmod hnum
  obtain ⟨hpaid, hupper⟩ := clockTwoCycleAdjacent_paidCoordinates hp hW haMod hbelow
  have hWeight : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hterminal : P z ↔ P (z + 1) := by
    have he : z + 1 = 2 + 4 ^ m * w := by dsimp only [z]; ring
    have hm : 1 + 3 ^ m * w ≤ 2 + 3 ^ m * w := by omega
    rw [he]
    exact triplingAgreement_of_positiveCycleInterval38 hp hW (Or.inl rfl) (Or.inr rfl)
      (m := m) (n := m) (u := w) (v := w)
      (by rw [max_eq_right hm]; exact hprice.trans_le hWeight) hbelow
  exact hpaid.trans ((clockTwoCycleAdjacent_label hp hcycleL).trans
    ((clockTwoCycleAdjacent_label hp hL).trans (hterminal.trans
      ((clockTwoCycleAdjacent_label hp hR).symm.trans
        ((clockTwoCycleAdjacent_label hp hcycleR).symm.trans hupper.symm)))))

private theorem clockTwoCycleAdjacent_price {q t w : ℕ} (ht : 0 < t)
    (hscale : 3 ^ 7 * (3 ^ (7 * q) * t) = 57 + 16 * (4 ^ (9 + q) * w)) :
    38 * (2 + 3 ^ (9 + q) * w) < 2 ^ (11 * q + 9) * t - 6 := by
  let m := 9 + q
  let B := 2 ^ (11 * q) * t
  have hB : 0 < B := by dsimp only [B]; positivity
  have hpow : ((3 : ℕ) ^ 8) ^ q ≤ (4 * (2 : ℕ) ^ 11) ^ q := Nat.pow_le_pow_left (by decide) q
  have hbound : 38 * 3 ^ m * (3 ^ 7 * (3 ^ (7 * q) * t)) ≤ (16 * 4 ^ m) * (400 * B) := calc
    _ = (38 * 3 ^ 16) * ((3 : ℕ) ^ 8) ^ q * t := by
      dsimp only [m]
      rw [pow_add (3 : ℕ) 9 q, pow_mul (3 : ℕ) 7 q, pow_add (3 : ℕ) 9 7,
        show (3 : ℕ) ^ 8 = 3 ^ 7 * 3 by decide, mul_pow]
      ring
    _ ≤ (400 * 2 ^ 22) * (4 * (2 : ℕ) ^ 11) ^ q * t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (by decide) hpow)
    _ = _ := by
      dsimp only [m, B]
      rw [mul_pow, ← pow_mul (2 : ℕ) 11 q, pow_add (4 : ℕ) 9 q,
        show (2 : ℕ) ^ 22 = 16 * 4 ^ 9 by decide]
      ring
  have hscaled : (16 * 4 ^ m) * (38 * 3 ^ m * w) ≤ (16 * 4 ^ m) * (400 * B) := calc
    _ = (38 * 3 ^ m) * (16 * (4 ^ m * w)) := by ring
    _ ≤ (38 * 3 ^ m) * (3 ^ 7 * (3 ^ (7 * q) * t)) := Nat.mul_le_mul_left _ (by
      change 16 * (4 ^ (9 + q) * w) ≤ _
      rw [hscale]
      exact Nat.le_add_left _ _)
    _ ≤ _ := hbound
  have hprice := Nat.le_of_mul_le_mul_left hscaled (by positivity)
  have hb : 2 ^ (11 * q + 9) * t = 512 * B := by dsimp only [B]; rw [pow_add]; norm_num; ring
  rw [hb, show 38 * (2 + 3 ^ (9 + q) * w) = 76 + 38 * 3 ^ m * w by dsimp only [m]; ring]
  clear * - hB hprice
  omega

/-- The displayed precision suffices for every period count. The coverage
predicate also admits any smaller fold count whose exact price fits. -/
theorem triplingClockTwoOddCycleAdjacentCovered_of_precision {q t : ℕ} (ht : Odd t)
    (ha : (2 ^ (11 * q + 4) * t) % 243 = 221)
    (hdiv : 2 ^ (22 + 2 * q) ∣ 3 ^ 7 * (3 ^ (7 * q) * t) - 57) :
    TriplingClockTwoOddCycleAdjacentCovered (32 * (2 ^ (11 * q + 4) * t) - 6) := by
  let u := 3 ^ (7 * q) * t
  have hu : 0 < u := by have := ht.pos; dsimp only [u]; positivity
  obtain ⟨w, hw⟩ := hdiv
  have hpow : (2 : ℕ) ^ (22 + 2 * q) = 16 * 4 ^ (9 + q) := by
    rw [show 22 + 2 * q = 4 + 2 * (9 + q) by omega, pow_add, pow_mul]
    rfl
  change 3 ^ 7 * u - 57 = 2 ^ (22 + 2 * q) * w at hw
  rw [hpow, mul_assoc] at hw
  have hscale : 3 ^ 7 * u = 57 + 16 * (4 ^ (9 + q) * w) := by norm_num at hw ⊢; omega
  have hb : 32 * (2 ^ (11 * q + 4) * t) = 2 ^ (11 * q + 9) * t := by
    rw [show 11 * q + 9 = (11 * q + 4) + 5 by omega, pow_add (2 : ℕ) (11 * q + 4) 5]
    norm_num
    ring
  exact ⟨q, t, 9 + q, w, ht, rfl, ha, hscale,
    by rw [hb]; exact clockTwoCycleAdjacent_price ht.pos hscale⟩

#print axioms triplingAgreement_of_positiveCycleInterval38
#print axioms triplingClockTwoOddCycle_departures
#print axioms triplingAgreement_of_clockTwoOddCycleAdjacentCovered
#print axioms triplingClockTwoOddCycleAdjacentCovered_of_precision

end CollatzConjecture
