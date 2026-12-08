import Collatz.Ledger.TriplingClockThirtyNineShallowMiddle

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 650000

private theorem clock38MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The two signed references land at 1 and 0 after ten steps.
Any remaining binary precision can be used to enter a positive phase. -/
theorem triplingPositive_signedNineEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b c n v : ℕ} (hv : Odd v)
    (hc : 81 * c + 1 = 2 ^ (10 + n) * v) (hmod : c % 9 = 1)
    (hprice : W c < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v (n / 2 + 1) (n % 2)) := by
  let z := 2 ^ n * v
  have hpow : 2 ^ (10 + n) * v = 2 ^ 10 * z := by rw [pow_add, mul_assoc]
  rw [hpow] at hc
  have hz : 0 < z := Nat.mul_pos (by positivity) hv.pos
  have hpos : 0 < c := by omega
  have hc' : (81 : ℤ) * (c : ℤ) + 1 = 1024 * (z : ℤ) := by exact_mod_cast hc
  have hl : (3 : ℤ) ^ 4 * (c : ℤ) = -1 + 2 ^ (10 + 0 : ℕ) * (z : ℤ) := by
    norm_num
    omega
  have hr : (3 : ℤ) ^ 2 * ((9 * c - 1 : ℕ) : ℤ) = -10 + 2 ^ (10 + 0 : ℕ) * (z : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]
    push_cast
    omega
  have hleft := triplingRationalReplay_scaled (m := 4) (k := 0) (g := 10) (E := 2)
    (A := 1) (a := -1) (by decide) hl (by decide) (by decide)
  have hright := triplingRationalReplay_scaled (m := 2) (k := 0) (g := 10) (E := 0)
    (A := 0) (a := -10) (by decide) hr (by decide) (by decide)
  simp only [pow_zero, one_mul, zero_add] at hleft hright
  have hphase := triplingRationalBridgePhase hp (X := v) (n := n) (E := 2) (i := n / 2 + 1)
    hv (by omega)
  have hphase' : P (1 + 3 ^ 2 * z) ↔ P (triplingMixedPhaseLabel v (n / 2 + 1) (n % 2)) := by
    convert hphase using 2
    dsimp [z]
    ring
  exact ((clock38MiddleLabel hp hright).trans
    (clock38MiddleLabel hp (shortcutFork_halvings n v))).symm.trans
      ((hbelow c hpos hmod hprice).symm.trans ((clock38MiddleLabel hp hleft).trans hphase'))

/-- The references 2 and 17 join consecutive mixed phases at the
strictly priced helper `2 + 2^(2*i+4)*v`. -/
theorem triplingPositive_phaseNext_fromTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b v i : ℕ} (hi : 2 ≤ i) (hv : Odd v)
    (hmod : (2 + 2 ^ (2 * i + 4) * v) % 9 = 1)
    (hprice : W (2 + 2 ^ (2 * i + 4) * v) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel v i 1) ↔ P (triplingMixedPhaseLabel v (i + 1) 1) := by
  by_cases h : i = 2
  · subst i
    let c := 2 + 2 ^ 8 * v
    have hc : 0 < c := by dsimp [c]; positivity
    have he : Even c := by rw [Nat.even_iff]; dsimp [c]; omega
    have hl : shortcutStep c = 1 + 2 ^ 7 * v := by
      rw [shortcutStep, ite_eq_left he]
      dsimp [c]
      omega
    have hQ : 9 * c - 1 = 17 + 2 ^ 8 * (9 * v) := by dsimp [c]; omega
    have hr : shortcutStep^[8] (9 * c - 1) = 2 + 3 ^ 5 * v := by
      rw [hQ, shortcutIterate_add_pow, show shortcutStep^[8] 17 = 2 by decide,
        show shortcutSlope 8 17 = 27 by decide]
      ring
    have hp2 := triplingRationalBridgePhase hp (X := v) (n := 7) (E := 0) (i := 2) hv (by decide)
    have hl' : P c ↔ P (triplingMixedPhaseLabel v 2 1) := by
      rw [hp c, hl]
      simpa only [pow_zero, one_mul, show 7 % 2 = 1 by decide] using hp2
    have hpaid := hbelow c hc hmod hprice
    exact hl'.symm.trans (hpaid.trans (by
      simpa only [triplingMixedPhaseLabel, one_ne_zero, ite_false] using clock38MiddleLabel hp hr))
  · exact triplingPositive_mixedAnchorBridge hp (A := 2) (H := 2 * i + 4) (m := 0)
      (l := 1) (r := 9) (ol := 0) (or := 3) (kl := i + 1) (kr := i - 3)
      (il := i) (ir := i + 1) (el := 1) (er := 1) (by decide) hv (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
      (by simpa only [pow_zero, one_mul] using hmod)
      (by simpa only [pow_zero, one_mul] using hprice) hbelow

private theorem clock38MixedThreeChecked :
    earlySignedCheck ⟨2 ^ 14 * 2585, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 2585 4374 243 2 1)
      0 (13, 1) (triplingDividedCofactorArm 2585 4374 1 0 1)
      [⟨1764693, 12, 0, 3, true, 0, 11, false⟩,
       ⟨1764696, 12, 0, 1, false, 12, 12, false⟩,
       ⟨3529389, 13, 0, 1, true, 12, 13, false⟩] = true := by decide

private theorem clock38MixedOneChecked :
    earlySignedCheck ⟨2 ^ 14 * 2585, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 2585 4374 27 2 1)
      0 (11, 0) (triplingDividedCofactorArm 2585 4374 1 0 1)
      [⟨1764693, 12, 0, 3, true, 0, 11, false⟩] = true := by decide

private theorem clock38D15Checked :
    earlySignedCheck ⟨2 ^ 24 * 2585, 2 ^ 24 * 4374⟩ (triplingDividedCofactorArm 2585 4374 9 8 1)
      0 (12, 1) (triplingDividedCofactorArm 2585 4374 1 0 1)
      [⟨27577, 6, 0, 0, true, 1, 6, true⟩,
       ⟨10342, 3, 1, 0, true, 6, 3, true⟩,
       ⟨1764990, 12, 0, 4, true, 3, 12, true⟩] = true := by decide

private theorem clock38D19Checked :
    earlySignedCheck ⟨2 ^ 14 * 2585, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 2585 4374 81 5 1)
      0 (8, 1) (triplingDividedCofactorArm 2585 4374 1 0 1)
      [⟨441226, 10, 0, 0, false, 1, 10, false⟩,
       ⟨3529740, 13, 0, 1, false, 10, 13, false⟩,
       ⟨110296, 8, 0, 0, false, 13, 8, false⟩] = true := by decide

private theorem clock38PlusSixChecked :
    earlySignedCheck ⟨2 ^ 20 * 55073, 2 ^ 20 * 118098⟩ (triplingDividedCofactorArm 55073 118098 1 6 1)
      0 (12, 1) (triplingDividedCofactorArm 55073 118098 1 0 1)
      [⟨16318, 4, 1, 0, true, 1, 4, true⟩,
       ⟨348141, 10, 0, 1, true, 4, 10, false⟩,
       ⟨1392580, 12, 0, 0, true, 10, 12, false⟩] = true := by decide

private theorem clock38SharedEntryChecked :
    earlySignedCheck ⟨2 ^ 20 * 55073, 2 ^ 20 * 118098⟩ (triplingDividedCofactorArm 55073 118098 1 6 1)
      0 (11, 1) (triplingDividedCofactorArm 55073 118098 1 88 243)
      [⟨696276, 11, 0, 4, false, 1, 11, true⟩] = true := by decide

private theorem clock38D23Checked :
    earlySignedCheck ⟨2 ^ 20 * 55073, 2 ^ 20 * 118098⟩ (triplingDividedCofactorArm 55073 118098 1 196 27)
      0 (13, 1) (triplingDividedCofactorArm 55073 118098 1 88 243)
      [⟨10911, 5, 0, 1, false, 1, 5, true⟩,
       ⟨11173258, 15, 0, 0, false, 5, 15, false⟩,
       ⟨2793312, 13, 0, 3, true, 15, 13, false⟩] = true := by decide

private theorem clock38D25Checked :
    earlySignedCheck ⟨2 ^ 20 * 1236053, 2 ^ 20 * 3188646⟩ (triplingDividedCofactorArm 1236053 3188646 1 1546 243)
      0 (10, 1) (triplingDividedCofactorArm 1236053 3188646 1 88 243)
      [⟨72342, 8, 0, 2, true, 1, 8, true⟩,
       ⟨72363, 8, 0, 1, true, 8, 8, true⟩,
       ⟨9046, 5, 0, 0, true, 8, 5, true⟩,
       ⟨289494, 10, 0, 4, true, 5, 10, true⟩] = true := by decide

private def clock38LowerOffset (D : ℕ) : ℕ :=
  if D = 14 then 1 else if D = 15 then 8 else if D = 19 then 5 else
    if D = 20 ∨ D = 21 then 88 else if D = 22 then 6 else
      if D = 23 ∨ D = 24 then 196 else if D = 25 then 1546 else 2

private def clock38LowerExcess (D : ℕ) : ℕ :=
  if 20 ≤ D then 0 else if D = 13 ∨ D = 14 then 6 else if D = 15 then 2 else
    if D = 16 ∨ D = 17 then 3 else if D = 18 ∨ D = 19 then 4 else 5

private def clock38LowerDenominatorExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 25 then 5 else if D = 23 ∨ D = 24 then 3 else 0

def triplingClockThirtyEightShallowMiddlePrice (D : ℕ) : ℕ :=
  if 20 ≤ D then 2 ^ 20 else if D = 15 then 2 ^ 24 else 2 ^ 14

private theorem clock38Reference : ∀ D : Fin 26, 11 ≤ D.val →
    clock38LowerDenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 38 (clock38LowerDenominatorExponent D.val)
        (clock38LowerExcess D.val) (clock38LowerOffset D.val) 1 := by decide

theorem triplingClockThirtyEightShallowMiddleLanding {D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 38 * v) :
    shortcutStep^[38] u = (clock38LowerOffset D + 3 ^ clock38LowerExcess D * v) /
      3 ^ clock38LowerDenominatorExponent D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (38 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock38Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock38Budget : ∀ D : Fin 26, 11 ≤ D.val →
    3 ^ D.val * triplingClockThirtyEightShallowMiddlePrice D.val ≤ 2 ^ (D.val - 3 + 38) := by decide

private theorem clock38Price {d D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 38 * v) :
    triplingClockThirtyEightShallowMiddlePrice D * v ≤ 2 ^ d * u := by
  have hcoeff := (clock38Budget ⟨D, by omega⟩ hmin).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 38 ≤ d + 38))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 38) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock38EvenBudget {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b v c : ℕ} (hv : Odd v) (hprice : 2 ^ 14 * v ≤ b)
    (h16 : c % 16 = 2 ∨ c % 16 = 6)
    (h1 : c % 243 ≠ 1) (h17 : c % 243 ≠ 226) (hbound : c ≤ 8198 * v) : W c < W b := by
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16)]; omega
  rw [triplingEvenHelper_weight_of_residues hW he (by omega) (by omega) h1 h17]
  exact hbound.trans_lt ((Nat.mul_lt_mul_of_pos_right (by decide : 8198 < 2 ^ 14) hv.pos).trans_le
    (hprice.trans ((extendedTriplingWeight_ge _).trans (hW.1 _))))

private theorem clock38MixedComparisons {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 4374 = 2585) (hprice : 2 ^ 14 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    (P v ↔ P (2 + 3 ^ 4 * v)) ∧ (P v ↔ P (2 + 3 ^ 5 * v)) ∧
      (P v ↔ P (2 + 3 ^ 6 * v)) ∧ (P v ↔ P (1 + 3 ^ 6 * v)) := by
  have h3 : P v ↔ P (triplingMixedPhaseLabel v 3 1) := by
    simpa only [triplingMixedPhaseLabel, one_ne_zero, ite_false, one_mul, add_zero, Nat.div_one,
      show (3 : ℕ) ^ (3 + 2) = 243 by decide,
      Nat.add_comm (243 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock38MixedThreeChecked hr hprice hbelow
  have hwidth : v = 2585 + 4374 * (v / 4374) := by
    rw [← hr]
    exact (Nat.mod_add_div _ _).symm
  let c := 2 + 2 ^ 8 * v
  have hc16 : c % 16 = 2 := by dsimp [c]; omega
  have hc243 : c % 243 = 73 := by dsimp [c]; omega
  have hc9 : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 243), hc243]
  have hcBudget : W c < W b := clock38EvenBudget hW hv hprice (.inl hc16)
    (by rw [hc243]; decide) (by rw [hc243]; decide) (by dsimp [c]; have := hv.pos; omega)
  have h23 := triplingPositive_phaseNext_fromTwo hp (i := 2) (by decide) hv hc9 hcBudget hbelow
  let d := (2048 * v + 2) / 3
  have hd : 3 * d = 2048 * v + 2 := by dsimp [d]; omega
  have hd16 : d % 16 = 6 := by omega
  have hd243 : d % 243 = 28 := by omega
  have hd9 : d % 9 = 1 := by rw [← Nat.mod_mod_of_dvd d (by decide : 9 ∣ 243), hd243]
  have hdBudget : W d < W b := clock38EvenBudget hW hv hprice (.inr hd16)
    (by rw [hd243]; decide) (by rw [hd243]; decide) (by have := hv.pos; omega)
  have h34 := triplingPositive_phaseNext_fromRationalTwoThirds hp (i := 3) (e := 1) (by decide)
    hv hd hd9 hdBudget hbelow
  let e := 6 + 2 ^ 13 * v
  have he16 : e % 16 = 6 := by dsimp [e]; omega
  have he243 : e % 243 = 91 := by dsimp [e]; omega
  have he9 : e % 9 = 1 := by rw [← Nat.mod_mod_of_dvd e (by decide : 9 ∣ 243), he243]
  have heBudget : W e < W b := clock38EvenBudget hW hv hprice (.inr he16)
    (by rw [he243]; decide) (by rw [he243]; decide) (by dsimp [e]; have := hv.pos; omega)
  have h45 := triplingPositive_sixPhaseBridge hp (i := 4) (e := 1) (by decide) (by decide)
    hv he9 heBudget hbelow
  have h5 := triplingRationalBridgePhase hp (X := v) (n := 0) (E := 6) (i := 5) hv (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [triplingMixedPhaseLabel] using h3.trans h23.symm
  · simpa [triplingMixedPhaseLabel] using h3
  · simpa [triplingMixedPhaseLabel] using h3.trans h34
  · simpa [triplingMixedPhaseLabel] using h3.trans (h34.trans (h45.trans h5.symm))

private theorem clock38ShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hres : v % 4374 = 2585)
    (hwide : 20 ≤ D → v % 118098 = 55073) (h25 : D = 25 → v % 3188646 = 1236053)
    (hprice : triplingClockThirtyEightShallowMiddlePrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((clock38LowerOffset D + 3 ^ clock38LowerExcess D * v) / 3 ^ clock38LowerDenominatorExponent D) := by
  by_cases hlate : 20 ≤ D
  · have hb : 2 ^ 20 * v ≤ b := by simpa only [triplingClockThirtyEightShallowMiddlePrice, ite_eq_left hlate] using hprice
    have hshift : P v ↔ P (6 + v) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 6] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock38PlusSixChecked (hwide hlate) hb hbelow
    have hy : P v ↔ P ((88 + v) / 243) := by
      apply hshift.trans
      symm
      simpa only [one_mul, Nat.div_one, Nat.add_comm v 6, Nat.add_comm v 88] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock38SharedEntryChecked (hwide hlate) hb hbelow
    have hmid : P v ↔ P ((196 + v) / 27) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 88, Nat.add_comm v 196] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock38D23Checked (hwide hlate) hb hbelow
    have hend (h : D = 25) : P v ↔ P ((1546 + v) / 243) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 88, Nat.add_comm v 1546] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock38D25Checked (h25 h) hb hbelow
    interval_cases D <;> norm_num [clock38LowerOffset, clock38LowerExcess, clock38LowerDenominatorExponent]
    all_goals first | exact hy | exact hshift | exact hmid | exact hend rfl
  by_cases h15 : D = 15
  · subst D
    norm_num [clock38LowerOffset, clock38LowerExcess, clock38LowerDenominatorExponent] at *
    simpa only [triplingClockThirtyEightShallowMiddlePrice, one_mul, add_zero, Nat.div_one,
      Nat.add_comm (9 * v) 8] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock38D15Checked hres hprice hbelow
  have hb : 2 ^ 14 * v ≤ b := by
    simpa only [triplingClockThirtyEightShallowMiddlePrice, ite_eq_right hlate, ite_eq_right h15] using hprice
  obtain ⟨h2, h3, h4, h5⟩ := clock38MixedComparisons hp hW hv hres hb hbelow
  have h1 : P v ↔ P (2 + 3 ^ 3 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one, show (3 : ℕ) ^ 3 = 27 by decide,
      Nat.add_comm (27 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock38MixedOneChecked hres hb hbelow
  have h19 : P v ↔ P (5 + 3 ^ 4 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one, show (3 : ℕ) ^ 4 = 81 by decide,
      Nat.add_comm (81 * v) 5] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock38D19Checked hres hb hbelow
  have hDle : D ≤ 19 := by omega
  interval_cases D <;> norm_num [clock38LowerOffset, clock38LowerExcess, clock38LowerDenominatorExponent]
  all_goals first
    | exact (h15 rfl).elim
    | exact h1
    | exact h2
    | exact h3
    | exact h4
    | exact h5
    | exact h19

theorem triplingAgreement_of_clockThirtyEightShallowMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 38 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 38 * v by positivity)) hshape
  have hres : v % 4374 = 2585 :=
    triplingUpperCofactorResidue (m := 7) (r := 2585) (by omega) (by decide) hshape hv (by decide)
  have hwide (h : 20 ≤ D) : v % 118098 = 55073 :=
    triplingUpperCofactorResidue (m := 10) (r := 55073) (by omega) (by decide) hshape hv (by decide)
  have h25 (h : D = 25) : v % 3188646 = 1236053 :=
    triplingUpperCofactorResidue (m := 13) (r := 1236053) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock38MiddleLabel hp (shortcutFork_halvings d u)).trans
    (clock38MiddleLabel hp (triplingClockThirtyEightShallowMiddleLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 38) hphase hshape
  have hcmp := clock38ShallowComparison hp hW hDlo hDhi hv hres hwide h25
    (clock38Price hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingPositive_signedNineEntry
#print axioms triplingPositive_phaseNext_fromTwo
#print axioms triplingClockThirtyEightShallowMiddleLanding
#print axioms triplingAgreement_of_clockThirtyEightShallowMiddle

end CollatzConjecture
