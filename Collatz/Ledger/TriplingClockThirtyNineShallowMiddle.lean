import Collatz.Ledger.TriplingClockFortyOneShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 650000

private theorem clock39MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock39PureFromLanding {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {E v : ℕ} (hE : 1 ≤ E) (hv : Odd v) : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
  simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using
    triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)

private theorem clock39WeightLower {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) (b : ℕ) :
    b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)

/-- The rational reference (2/3) and the integer upper reference 5
connect adjacent phases of either parity at a single paid helper. -/
theorem triplingPositive_phaseNext_fromRationalTwoThirds {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b c i e v : ℕ} (he : e ≤ 1) (hv : Odd v)
    (hc : 3 * c = 2 ^ (2 * i + 4 + e) * v + 2) (hmod : c % 9 = 1)
    (hprice : W c < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel v i e) ↔ P (triplingMixedPhaseLabel v (i + 1) e) := by
  let y := 2 ^ (2 * i + e) * v
  have hlow : 3 * c = 16 * y + 2 := by
    rw [hc, show 2 * i + 4 + e = 4 + (2 * i + e) by omega, pow_add]
    simp only [y, mul_assoc, show (2 : ℕ) ^ 4 = 16 by decide]
  have hpos : 0 < c := by omega
  have hev : c % 2 = 0 := by omega
  have hodd : ¬ Even (c / 2) := by rw [Nat.even_iff]; omega
  have hfirst : shortcutStep c = c / 2 := by
    rw [shortcutStep, ite_eq_left (Nat.even_iff.mpr hev)]
  have hsecond : shortcutStep (c / 2) = 1 + 4 * y := by
    rw [shortcutStep, ite_eq_right hodd]
    omega
  have hleft : shortcutStep^[2] c = 1 + 2 ^ (2 * i + 2 + e) * v := by
    rw [show shortcutStep^[2] c = shortcutStep (shortcutStep c) by rfl, hfirst, hsecond,
      show 2 * i + 2 + e = 2 + (2 * i + e) by omega, pow_add]
    simp only [show (2 : ℕ) ^ 2 = 4 by decide, y, mul_assoc]
  have hshape : 9 * c - 1 = 5 + 2 ^ 4 * (3 * y) := by omega
  have hright : shortcutStep^[4] (9 * c - 1) = 1 + 2 ^ (2 * i + e) * (3 ^ 2 * v) := by
    rw [hshape, shortcutIterate_add_pow, show shortcutStep^[4] 5 = 1 by decide,
      show shortcutSlope 4 5 = 3 by decide]
    dsimp [y]
    ring
  have hl := triplingRationalBridgePhase hp (X := v) (n := 2 * i + 2 + e) (E := 0) (i := i) hv (by omega)
  simp only [pow_zero, one_mul] at hl
  have hl' : P (1 + 2 ^ (2 * i + 2 + e) * v) ↔ P (triplingMixedPhaseLabel v i e) := by
    simpa only [show (2 * i + 2 + e) % 2 = e by omega] using hl
  have hr := triplingRationalBridgePhase hp (X := v) (n := 2 * i + e) (E := 2) (i := i + 1) hv (by omega)
  have hr' : P (1 + 2 ^ (2 * i + e) * (3 ^ 2 * v)) ↔ P (triplingMixedPhaseLabel v (i + 1) e) := by
    simpa only [show (2 * i + e) % 2 = e by omega] using hr
  exact hl'.symm.trans ((clock39MiddleLabel hp hleft).symm.trans
    ((hbelow c hpos hmod hprice).trans ((clock39MiddleLabel hp hright).trans hr')))

private def clock39NineFamily : TriplingAffineCofactorFamily := ⟨4374, 199, 2 ^ 6, 1, 0, 9, 0⟩
private def clock39ThreeFiveFamily : TriplingAffineCofactorFamily := ⟨4374, 199, 2 ^ 25, 1, 0, 27, 0⟩
private def clock39TwoFortyThreeFamily : TriplingAffineCofactorFamily := ⟨4374, 199, 2 ^ 24, 1, 0, 243, 8⟩
private def clock39QuadFamily : TriplingAffineCofactorFamily := ⟨486, 199, 2 ^ 27, 1, 0, 9, 4⟩
private def clock39ShiftFamily : TriplingAffineCofactorFamily := ⟨486, 199, 2 ^ 21, 1, 0, 1, 3⟩

private def clock39NineStep : EarlySignedStep := ⟨271701, 13, 0, 3, true, 1, 13, false⟩

private theorem clock39NineChecked :
    (⟨0, 0, [clock39NineStep], (13, 1)⟩ : TriplingAffineCofactorChart).checked clock39NineFamily = true := by decide

private theorem clock39ThreeFiveChecked :
    (⟨0, 0, [clock39NineStep, ⟨50950, 9, 1, 0, false, 13, 9, false⟩,
        ⟨1086867, 15, 0, 2, false, 9, 15, false⟩], (15, 1)⟩ :
      TriplingAffineCofactorChart).checked clock39ThreeFiveFamily = true := by decide

private theorem clock39TwoFortyThreeChecked :
    (⟨0, 0, [clock39NineStep, ⟨57322, 6, 3, 0, false, 13, 6, false⟩,
        ⟨13043908, 17, 1, 0, false, 6, 17, false⟩], (17, 1)⟩ :
      TriplingAffineCofactorChart).checked clock39TwoFortyThreeFamily = true := by decide

private theorem clock39QuadChecked :
    (⟨0, 0, [⟨1224648, 12, 0, 2, false, 1, 12, false⟩, ⟨581230, 3, 5, 0, true, 12, 3, false⟩,
      ⟨9797212, 15, 0, 0, true, 3, 15, false⟩, ⟨9567, 5, 0, 2, true, 15, 5, true⟩], (5, 1)⟩ :
      TriplingAffineCofactorChart).checked clock39QuadFamily = true := by decide

private theorem clock39ShiftChecked :
    (⟨0, 0, [⟨9558, 5, 0, 4, true, 0, 4, true⟩], (5, 1)⟩ :
      TriplingAffineCofactorChart).checked clock39ShiftFamily = true := by decide

private theorem clock39Nine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 199) (hprice : 2 ^ 6 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (9 * v) := by
  simpa only [clock39NineFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock39NineChecked hr (Nat.mod_one _).symm hprice hbelow

private def clock39PositiveWindowPrice : ℕ := 1048576 * triplingPositiveSmallPhaseBase 1 7 + 1

private theorem clock39ThroughFive {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 4374 = 199) (hprice : clock39PositiveWindowPrice * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    (P v ↔ P (81 * v)) ∧ (P v ↔ P (243 * v)) ∧ (P v ↔ P (2 + 3 ^ 7 * v)) := by
  have h9 := clock39Nine hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 6 ≤ clock39PositiveWindowPrice)).trans hprice) hbelow
  have hcap : 1048576 * triplingPositiveSmallPhaseBase v 7 < W b := by
    have hbase : triplingPositiveSmallPhaseBase v 7 ≤ triplingPositiveSmallPhaseBase 1 7 * v := by
      unfold triplingPositiveSmallPhaseBase
      rw [mul_one, add_mul, one_mul, mul_assoc]
      exact Nat.add_le_add hv.pos le_rfl
    exact (Nat.mul_le_mul_left _ hbase).trans_lt (by
      rw [← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hv.pos).trans_le
        (hprice.trans (clock39WeightLower hW b)))
  have h4 : P v ↔ P (81 * v) := h9.trans (triplingPositive_smallPhaseCapWindow hp hW.2.1 hv (a := 4)
    (z := 8) (by decide) (by decide) hcap hbelow)
  let c := (4096 * v + 2) / 3
  have hc : 3 * c = 4096 * v + 2 := by dsimp [c]; omega
  have h16 : c % 16 = 6 := by omega
  have h243 : c % 243 = 28 := by dsimp [c]; omega
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have hmod : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 243), h243]
  have hlight := triplingEvenHelper_weight_of_residues hW he (by omega) (by omega)
    (by rw [h243]; decide) (by rw [h243]; decide)
  have hbudget : c < b := by
    calc
      c ≤ 4096 * v + 2 := Nat.div_le_self _ _
      _ ≤ 4098 * v := by have := hv.pos; omega
      _ < clock39PositiveWindowPrice * v := Nat.mul_lt_mul_of_pos_right (by decide) hv.pos
      _ ≤ b := hprice
  have h45 := triplingPositive_phaseNext_fromRationalTwoThirds hp (i := 4) (e := 0) (by decide)
    hv hc hmod (hlight.le.trans_lt (hbudget.trans_le (clock39WeightLower hW b))) hbelow
  have h5 : P v ↔ P (243 * v) := h4.trans h45
  let d := 6 + 2 ^ 14 * v
  have hd16 : d % 16 = 6 := by dsimp [d]; omega
  have hd243 : d % 243 = 91 := by dsimp [d]; omega
  have hde : d % 2 = 0 := by rw [← Nat.mod_mod_of_dvd d (by decide : 2 ∣ 16), hd16]
  have hdmod : d % 9 = 1 := by rw [← Nat.mod_mod_of_dvd d (by decide : 9 ∣ 243), hd243]
  have hdlight := triplingEvenHelper_weight_of_residues hW hde (by omega) (by omega)
    (by rw [hd243]; decide) (by rw [hd243]; decide)
  have hdBudget : d < b := by
    calc
      d ≤ 16390 * v := by dsimp [d]; have := hv.pos; omega
      _ < clock39PositiveWindowPrice * v := Nat.mul_lt_mul_of_pos_right (by decide) hv.pos
      _ ≤ b := hprice
  exact ⟨h4, h5, h5.trans (triplingPositive_mixedFromSix hp (i := 5) (by decide) hv hdmod
    (hdlight.le.trans_lt (hdBudget.trans_le (clock39WeightLower hW b))) hbelow)⟩

private theorem clock39PlusFortyFourChecked :
    earlySignedCheck ⟨2 ^ 21 * 199, 2 ^ 21 * 4374⟩ (triplingDividedCofactorArm 199 4374 1 44 243)
      0 (0, 0) (triplingDividedCofactorArm 199 4374 1 0 1)
      [⟨1062, 5, 0, 2, true, 1, 5, true⟩, ⟨270, 3, 0, 3, true, 5, 3, true⟩,
        ⟨81, 1, 0, 4, true, 3, 1, true⟩] = true := by decide

private theorem clock39PlusNinetyEightChecked :
    earlySignedCheck ⟨2 ^ 21 * 4573, 2 ^ 21 * 13122⟩ (triplingDividedCofactorArm 4573 13122 1 98 27)
      0 (14, 1) (triplingDividedCofactorArm 4573 13122 1 44 243)
      [⟨66420, 8, 0, 4, false, 1, 8, true⟩, ⟨2125666, 13, 0, 0, false, 8, 13, false⟩,
       ⟨797122, 10, 1, 0, false, 13, 10, false⟩, ⟨4251312, 14, 0, 3, true, 10, 14, false⟩] = true := by decide

private theorem clock39SevenSeventyThreeEvenChecked :
    earlySignedCheck ⟨2 ^ 21 * 3009511, 2 ^ 21 * 6377292⟩ ⟨12388, 26244⟩
      0 (15, 2) ⟨12385, 26244⟩
      [⟨352278, 10, 0, 2, true, 2, 10, true⟩, ⟨11274012, 15, 0, 3, true, 10, 15, true⟩,
       ⟨11275524, 15, 0, 4, false, 15, 15, true⟩] = true := by decide

private theorem clock39SevenSeventyThreeOddChecked :
    earlySignedCheck ⟨2 ^ 21 * 6198157, 2 ^ 21 * 6377292⟩ ⟨25510, 26244⟩
      0 (12, 2) ⟨25507, 26244⟩
      [⟨181387, 8, 0, 0, true, 2, 8, true⟩, ⟨5804379, 13, 0, 4, true, 8, 13, true⟩,
       ⟨2902230, 12, 0, 4, true, 13, 12, true⟩] = true := by decide

private theorem clock39PlusSevenSeventyThree {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 3188646 = 3009511) (hraw : 2 ^ 21 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((44 + v) / 243) ↔ P ((773 + v) / 243) := by
  let t := v / 3188646
  let j := t / 2
  have hv : v = 3009511 + 3188646 * t := by
    rw [← hr]
    exact (Nat.mod_add_div _ _).symm
  by_cases h : t % 2 = 0
  · have hb : v = 3009511 + 6377292 * j := by dsimp [j]; omega
    have hl : (44 + v) / 243 = 12385 + 26244 * j := by omega
    have hu : (773 + v) / 243 = 12388 + 26244 * j := by omega
    have hf : (⟨2 ^ 21 * 3009511, 2 ^ 21 * 6377292⟩ : EarlySignedAffine).value j ≤ b := by
      change 2 ^ 21 * 3009511 + (2 ^ 21 * 6377292) * j ≤ b
      rw [mul_assoc, ← mul_add, ← hb]
      exact hraw
    rw [hl, hu]
    exact earlySignedCheck_sound hp hW clock39SevenSeventyThreeEvenChecked j hf hbelow
  · have hb : v = 6198157 + 6377292 * j := by dsimp [j]; omega
    have hl : (44 + v) / 243 = 25507 + 26244 * j := by omega
    have hu : (773 + v) / 243 = 25510 + 26244 * j := by omega
    have hf : (⟨2 ^ 21 * 6198157, 2 ^ 21 * 6377292⟩ : EarlySignedAffine).value j ≤ b := by
      change 2 ^ 21 * 6198157 + (2 ^ 21 * 6377292) * j ≤ b
      rw [mul_assoc, ← mul_add, ← hb]
      exact hraw
    rw [hl, hu]
    exact earlySignedCheck_sound hp hW clock39SevenSeventyThreeOddChecked j hf hbelow

def triplingClockThirtyNineShallowMiddleOffset (D : ℕ) : ℕ :=
  if D = 19 then 8 else if D = 15 then 4 else if D = 20 ∨ D = 21 then 44 else
    if D = 22 then 3 else if D = 23 ∨ D = 24 then 98 else if D = 25 then 773 else
      1 + (39 - triplingUpperHalvingClock D) % 2

def triplingClockThirtyNineShallowMiddleExponent (D : ℕ) : ℕ :=
  if 20 ≤ D then 0 else triplingUpperHalvingExcess D + (39 - triplingUpperHalvingClock D + 1) / 2

private def clock39ShallowDenominatorExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 25 then 5 else if D = 23 ∨ D = 24 then 3 else 0

def triplingClockThirtyNineShallowMiddleDivisor (D : ℕ) : ℕ := 3 ^ clock39ShallowDenominatorExponent D

def triplingClockThirtyNineShallowMiddlePrice (D : ℕ) : ℕ :=
  if 20 ≤ D then 2 ^ 21 else if D = 19 then 2 ^ 24 else if D = 18 then 2 ^ 25 else
    if D = 16 ∨ D = 17 then 2 ^ 6 else if D = 15 then 2 ^ 27 else clock39PositiveWindowPrice

private theorem clock39ShallowReference : ∀ D : Fin 26, 11 ≤ D.val →
    clock39ShallowDenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 39 (clock39ShallowDenominatorExponent D.val)
        (triplingClockThirtyNineShallowMiddleExponent D.val) (triplingClockThirtyNineShallowMiddleOffset D.val) 1 := by decide

theorem triplingClockThirtyNineShallowMiddleLanding {D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 39 * v) :
    shortcutStep^[39] u = (triplingClockThirtyNineShallowMiddleOffset D +
      3 ^ triplingClockThirtyNineShallowMiddleExponent D * v) / triplingClockThirtyNineShallowMiddleDivisor D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (39 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock39ShallowReference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [triplingClockThirtyNineShallowMiddleDivisor, ← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock39ShallowBudget : ∀ D : Fin 26, 11 ≤ D.val →
    3 ^ D.val * triplingClockThirtyNineShallowMiddlePrice D.val ≤ 2 ^ (D.val - 3 + 39) := by decide

private theorem clock39ShallowPrice {d D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 39 * v) :
    triplingClockThirtyNineShallowMiddlePrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock39ShallowBudget ⟨D, by omega⟩ hmin
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 39 ≤ d + 39))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 39) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock39ShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hrec : v % 4374 = 199)
    (hwide : 23 ≤ D → v % 13122 = 4573) (h25 : D = 25 → v % 3188646 = 3009511)
    (hbudget : triplingClockThirtyNineShallowMiddlePrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((triplingClockThirtyNineShallowMiddleOffset D + 3 ^ triplingClockThirtyNineShallowMiddleExponent D * v) /
      triplingClockThirtyNineShallowMiddleDivisor D) := by
  have hsmall : v % 486 = 199 := by rw [← Nat.mod_mod_of_dvd v (by decide : 486 ∣ 4374), hrec]
  by_cases hlate : 20 ≤ D
  · have hb : 2 ^ 21 * v ≤ b := by simpa only [triplingClockThirtyNineShallowMiddlePrice, ite_eq_left hlate] using hbudget
    have hfirst : P v ↔ P ((44 + v) / 243) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW
          (by decide) (by decide) (by decide) (by decide) clock39PlusFortyFourChecked hrec hb hbelow
    have hshift : P v ↔ P (3 + v) := by
      simpa only [clock39ShiftFamily, one_mul, add_zero, Nat.add_comm] using
        triplingAgreement_of_affineCofactorChart hp hW clock39ShiftChecked hsmall (Nat.mod_one _).symm hb hbelow
    have hsecond (h : 23 ≤ D) : P v ↔ P ((98 + v) / 27) := by
      have hh := triplingAgreement_of_dividedAffineCofactorPath hp hW
        (by decide) (by decide) (by decide) (by decide) clock39PlusNinetyEightChecked (hwide h) hb hbelow
      exact hfirst.trans (by simpa only [one_mul, Nat.add_comm] using hh)
    have hlast (h : D = 25) := hfirst.trans (clock39PlusSevenSeventyThree hp hW (h25 h) hb hbelow)
    interval_cases D <;>
      norm_num [triplingClockThirtyNineShallowMiddleOffset, triplingClockThirtyNineShallowMiddleExponent,
        triplingClockThirtyNineShallowMiddleDivisor, clock39ShallowDenominatorExponent]
    all_goals first | exact hfirst | exact hshift | exact hsecond (by decide) | exact hlast rfl
  have h19 : D ≤ 19 := by omega
  by_cases hearly : D ≤ 14
  · have hprice : clock39PositiveWindowPrice * v ≤ b := by
      simpa only [triplingClockThirtyNineShallowMiddlePrice, ite_eq_right hlate,
        show D ≠ 19 by omega, show D ≠ 18 by omega, show D ≠ 15 by omega,
        show ¬ (D = 16 ∨ D = 17) by omega, ite_false] using hbudget
    obtain ⟨h4, h5, hm5⟩ := clock39ThroughFive hp hW hv hrec hprice hbelow
    interval_cases D <;>
      norm_num [triplingClockThirtyNineShallowMiddleOffset, triplingClockThirtyNineShallowMiddleExponent,
        triplingClockThirtyNineShallowMiddleDivisor, clock39ShallowDenominatorExponent,
        triplingUpperHalvingClock, triplingUpperHalvingExcess]
    · exact h4.trans (clock39PureFromLanding hp (E := 5) (by decide) hv).symm
    · exact h4.trans (clock39PureFromLanding hp (E := 5) (by decide) hv).symm
    · exact h5.trans (clock39PureFromLanding hp (E := 6) (by decide) hv).symm
    · exact hm5
  have h15 : 15 ≤ D := by omega
  interval_cases D <;>
    norm_num [triplingClockThirtyNineShallowMiddleOffset, triplingClockThirtyNineShallowMiddleExponent,
      triplingClockThirtyNineShallowMiddleDivisor, clock39ShallowDenominatorExponent,
      triplingUpperHalvingClock, triplingUpperHalvingExcess]
  · simpa only [clock39QuadFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock39QuadChecked hsmall (Nat.mod_one _).symm hbudget hbelow
  · exact (clock39Nine hp hW hrec hbudget hbelow).trans (clock39PureFromLanding hp (E := 3) (by decide) hv).symm
  · exact (clock39Nine hp hW hrec hbudget hbelow).trans (clock39PureFromLanding hp (E := 3) (by decide) hv).symm
  · have h : P v ↔ P (27 * v) := by
      simpa only [clock39ThreeFiveFamily, one_mul, add_zero] using
        triplingAgreement_of_affineCofactorChart hp hW clock39ThreeFiveChecked hrec (Nat.mod_one _).symm hbudget hbelow
    exact h.trans (clock39PureFromLanding hp (E := 4) (by decide) hv).symm
  · simpa only [clock39TwoFortyThreeFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock39TwoFortyThreeChecked hrec (Nat.mod_one _).symm hbudget hbelow

theorem triplingAgreement_of_clockThirtyNineShallowMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 39 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 39 * v by positivity)) hshape
  have hrec : v % 4374 = 199 :=
    triplingUpperCofactorResidue (m := 7) (r := 199) (by omega) (by decide) hshape hv (by decide)
  have hwide (h : 23 ≤ D) : v % 13122 = 4573 :=
    triplingUpperCofactorResidue (m := 8) (r := 4573) (by omega) (by decide) hshape hv (by decide)
  have h25 (h : D = 25) : v % 3188646 = 3009511 :=
    triplingUpperCofactorResidue (m := 13) (r := 3009511) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock39MiddleLabel hp (shortcutFork_halvings d u)).trans
    (clock39MiddleLabel hp (triplingClockThirtyNineShallowMiddleLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 39) hphase hshape
  have hcmp := clock39ShallowComparison hp hW hDlo hDhi hv hrec hwide h25
    (clock39ShallowPrice hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingPositive_phaseNext_fromRationalTwoThirds
#print axioms triplingClockThirtyNineShallowMiddleLanding
#print axioms triplingAgreement_of_clockThirtyNineShallowMiddle

end CollatzConjecture
