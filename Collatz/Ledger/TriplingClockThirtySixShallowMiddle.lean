import Collatz.Ledger.TriplingClockThirtySevenShallowMiddle

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 650000

private theorem clock36MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock36ShortPairReferences {g : ℕ} (hg : g = 11 ∨ g = 12) :
    TriplingScaledClockReplay 4 g 0 (g - 10) (g - 10) 154 ∧
    TriplingScaledClockReplay 2 g 0 (g - 9) (g - 10) 163 ∧
    TriplingScaledClockReplay 2 g 0 5 (if g = 11 then 20 else 10) 145 ∧
    TriplingScaledClockReplay 0 g 0 5 (if g = 11 then 20 else 10) 162 := by
  rcases hg with rfl | rfl <;> decide

/-- At precision 11 or 12, the same paid pair already has a common upper
iterate. The two lower arms need only the indicated shorter profiles. -/
theorem triplingPositive_shortPairedRational {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b c g v : ℕ} (hg : g = 11 ∨ g = 12)
    (hc : 81 * c = 2 ^ g * v + 154) (hmod : c % 9 = 1)
    (hcPrice : W c < W b) (hdPrice : W (9 * c + 1) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (g - 10 + 3 ^ (g - 10) * v) ↔ P (g - 10 + 3 ^ (g - 9) * v) := by
  let d := 9 * c + 1
  have hcPos : 0 < c := by omega
  have hdPos : 0 < d := by dsimp [d]; positivity
  have hdMod : d % 9 = 1 := by dsimp [d]; omega
  have hc' : (81 : ℤ) * (c : ℤ) = 2 ^ g * (v : ℤ) + 154 := by exact_mod_cast hc
  have hcl : (3 : ℤ) ^ 4 * (c : ℤ) = 154 + 2 ^ (g + 0 : ℕ) * (v : ℤ) := by norm_num; omega
  have hcu : (3 : ℤ) ^ 2 * ((9 * c - 1 : ℕ) : ℤ) = 145 + 2 ^ (g + 0 : ℕ) * (v : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]
    push_cast
    omega
  have hdl : (3 : ℤ) ^ 2 * (d : ℤ) = 163 + 2 ^ (g + 0 : ℕ) * (v : ℤ) := by dsimp [d]; omega
  have hdu : (3 : ℤ) ^ 0 * ((9 * d - 1 : ℕ) : ℤ) = 162 + 2 ^ (g + 0 : ℕ) * (v : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * d)]
    dsimp [d]
    omega
  obtain ⟨hLc, hLd, hUc, hUd⟩ := clock36ShortPairReferences hg
  have hL := triplingRationalReplay_scaled (by omega : 0 ≤ 4) hcl hLc.1 hLc.2
  have hR := triplingRationalReplay_scaled (by omega : 0 ≤ 2) hdl hLd.1 hLd.2
  have hU := triplingRationalReplay_scaled (by omega : 0 ≤ 2) hcu hUc.1 hUc.2
  have hV := triplingRationalReplay_scaled (by omega : 0 ≤ 0) hdu hUd.1 hUd.2
  simp only [pow_zero, one_mul] at hL hR hU hV
  have hupper := (clock36MiddleLabel hp hU).trans (clock36MiddleLabel hp hV).symm
  exact (clock36MiddleLabel hp hL).symm.trans ((hbelow c hcPos hmod hcPrice).trans
    (hupper.trans ((hbelow d hdPos hdMod hdPrice).symm.trans (clock36MiddleLabel hp hR))))

/-- The references 2 and 22, with binary precisions six and eight, connect
the first two mixed phases for an odd cofactor in the admissible residue. -/
theorem triplingPositive_mixedOneTwo_of_twoHelpers {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b v : ℕ} (hv : Odd v) (hr : v % 9 = 8)
    (hcPrice : W (2 + 64 * v) < W b) (hdPrice : W (22 + 768 * v) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 + 27 * v) ↔ P (2 + 81 * v) := by
  let c := 2 + 2 ^ 6 * v
  let d := 22 + 2 ^ 8 * (3 * v)
  have hcPos : 0 < c := by dsimp [c]; positivity
  have hdPos : 0 < d := by dsimp [d]; positivity
  have hcMod : c % 9 = 1 := by dsimp [c]; omega
  have hdMod : d % 9 = 1 := by dsimp [d]; omega
  have hL : shortcutStep^[6] c = 2 + 27 * v := by
    change shortcutStep^[6] (2 + 2 ^ 6 * v) = 2 + 27 * v
    rw [shortcutIterate_add_pow, show shortcutStep^[6] 2 = 2 by decide,
      show shortcutSlope 6 2 = 27 by decide]
  have hQ : 9 * c - 1 = 17 + 2 ^ 6 * (9 * v) := by dsimp [c]; omega
  have hR : shortcutStep^[6] (9 * c - 1) = 8 + 243 * v := by
    rw [hQ, shortcutIterate_add_pow, show shortcutStep^[6] 17 = 8 by decide,
      show shortcutSlope 6 17 = 27 by decide]
    ring
  have hM : shortcutStep^[8] d = 8 + 243 * v := by
    change shortcutStep^[8] (22 + 2 ^ 8 * (3 * v)) = 8 + 243 * v
    rw [shortcutIterate_add_pow, show shortcutStep^[8] 22 = 8 by decide,
      show shortcutSlope 8 22 = 81 by decide]
    ring
  have hV : 9 * d - 1 = 197 + 2 ^ 8 * (27 * v) := by dsimp [d]; omega
  have hN : shortcutStep^[8] (9 * d - 1) = 7 + 243 * v := by
    rw [hV, shortcutIterate_add_pow, show shortcutStep^[8] 197 = 7 by decide,
      show shortcutSlope 8 197 = 9 by decide]
    ring
  have hv2 := Nat.odd_iff.mp hv
  have hev : Even (7 + 243 * v) := Nat.even_iff.mpr (by omega)
  have hod : ¬ Even (2 + 81 * v) := by rw [Nat.even_iff]; omega
  have hj : shortcutStep (7 + 243 * v) = shortcutStep (2 + 81 * v) := by
    simp only [shortcutStep, hev, hod, ite_true, ite_false]
    omega
  have hlast : P (7 + 243 * v) ↔ P (2 + 81 * v) := by rw [hp (7 + 243 * v), hp (2 + 81 * v), hj]
  have hdPrice' : W d < W b := by
    rw [show d = 22 + 768 * v by dsimp [d]; omega]
    exact hdPrice
  have hjoin := (clock36MiddleLabel hp hR).trans (clock36MiddleLabel hp hM).symm
  exact (clock36MiddleLabel hp hL).symm.trans ((hbelow c hcPos hcMod hcPrice).trans
    (hjoin.trans ((hbelow d hdPos hdMod hdPrice').trans ((clock36MiddleLabel hp hN).trans hlast))))

private theorem clock36MixedZeroChecked :
    earlySignedCheck ⟨2 ^ 14 * 3779, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 3779 4374 9 2 1)
      0 (9, 0) (triplingDividedCofactorArm 3779 4374 1 0 1)
      [⟨644949, 10, 0, 3, true, 0, 9, false⟩] = true := by decide

private theorem clock36ZeroOneChecked :
    earlySignedCheck ⟨2 ^ 14 * 3779, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 3779 4374 27 2 1)
      0 (12, 0) (triplingDividedCofactorArm 3779 4374 9 2 1)
      [⟨5159646, 13, 0, 3, false, 0, 12, false⟩,
       ⟨5159649, 13, 0, 1, true, 12, 12, false⟩] = true := by decide

private theorem clock36OneTwoChecked :
    earlySignedCheck ⟨2 ^ 14 * 3779, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 3779 4374 81 2 1)
      0 (9, 1) (triplingDividedCofactorArm 3779 4374 27 2 1)
      [⟨241858, 7, 1, 0, false, 0, 6, false⟩,
       ⟨2902294, 9, 2, 0, false, 6, 8, false⟩] = true := by decide

private theorem clock36TwoThreeChecked :
    earlySignedCheck ⟨2 ^ 14 * 3779, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 3779 4374 243 2 1)
      0 (9, 0) (triplingDividedCofactorArm 3779 4374 81 2 1)
      [⟨644950, 10, 0, 0, false, 0, 9, false⟩] = true := by decide

private theorem clock36ThreeFourChecked :
    earlySignedCheck ⟨2 ^ 14 * 3779, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 3779 4374 81 0 1)
      0 (12, 1) (triplingDividedCofactorArm 3779 4374 243 2 1)
      [⟨7739398, 12, 1, 0, false, 1, 12, false⟩] = true := by decide

private theorem clock36D19Checked :
    earlySignedCheck ⟨2 ^ 14 * 3779, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 3779 4374 81 20 1)
      0 (13, 1) (triplingDividedCofactorArm 3779 4374 9 2 1)
      [⟨5804938, 10, 2, 0, false, 1, 10, false⟩,
       ⟨15479812, 13, 1, 0, false, 10, 13, false⟩] = true := by decide

private theorem clock36D15Checked :
    earlySignedCheck ⟨2 ^ 20 * 3779, 2 ^ 20 * 39366⟩ (triplingDividedCofactorArm 3779 39366 1 3 1)
      0 (12, 1) (triplingDividedCofactorArm 3779 39366 1 0 1)
      [⟨71650, 10, 0, 0, false, 1, 10, false⟩,
       ⟨286578, 12, 0, 4, true, 10, 12, true⟩] = true := by decide

private theorem clock36CommonChecked :
    earlySignedCheck ⟨2 ^ 18 * 161243, 2 ^ 18 * 354294⟩ (triplingDividedCofactorArm 161243 354294 1 352 243)
      0 (9, 1) (triplingDividedCofactorArm 161243 354294 1 0 1)
      [⟨11944, 2, 2, 0, true, 1, 2, true⟩,
       ⟨679455, 11, 0, 3, true, 2, 11, true⟩,
       ⟨679698, 11, 0, 3, true, 11, 11, true⟩,
       ⟨169938, 9, 0, 4, true, 11, 9, true⟩] = true := by decide

private theorem clock36D22Checked :
    earlySignedCheck ⟨2 ^ 20 * 43145, 2 ^ 20 * 118098⟩ (triplingDividedCofactorArm 43145 118098 1 19 9)
      0 (10, 1) (triplingDividedCofactorArm 43145 118098 1 0 1)
      [⟨818146, 10, 1, 0, false, 1, 10, false⟩,
       ⟨1090854, 12, 0, 3, true, 10, 12, true⟩,
       ⟨272727, 10, 0, 4, true, 12, 10, true⟩] = true := by decide

private theorem clock36D23Checked :
    earlySignedCheck ⟨2 ^ 18 * 161243, 2 ^ 18 * 1062882⟩ (triplingDividedCofactorArm 161243 1062882 1 757 81)
      0 (13, 1) (triplingDividedCofactorArm 161243 1062882 1 352 243)
      [⟨454194, 12, 0, 3, true, 1, 12, true⟩,
       ⟨113571, 10, 0, 2, true, 12, 10, true⟩,
       ⟨454500, 12, 0, 2, true, 10, 12, false⟩,
       ⟨909144, 13, 0, 4, true, 12, 13, true⟩] = true := by decide

private theorem clock36D25Checked :
    earlySignedCheck ⟨2 ^ 18 * 161243, 2 ^ 18 * 28697814⟩ (triplingDividedCofactorArm 161243 28697814 1 4969 2187)
      0 (6, 1) (triplingDividedCofactorArm 161243 28697814 1 352 243)
      [⟨134406, 15, 0, 3, true, 1, 15, true⟩,
       ⟨33615, 13, 0, 4, true, 15, 13, true⟩,
       ⟨16848, 12, 0, 4, true, 13, 12, true⟩,
       ⟨270, 6, 0, 3, false, 12, 6, true⟩] = true := by decide

private def clock36LowerOffset (D : ℕ) : ℕ :=
  if D = 14 then 1 else if D = 15 then 3 else if D = 19 then 20 else
    if D = 20 ∨ D = 21 then 352 else if D = 22 then 19 else
      if D = 23 ∨ D = 24 then 757 else if D = 25 then 4969 else 2

private def clock36LowerExcess (D : ℕ) : ℕ :=
  if D = 15 ∨ 20 ≤ D then 0 else if D = 13 ∨ D = 14 then 5 else
    if D = 16 ∨ D = 17 then 2 else if D = 18 then 3 else 4

private def clock36LowerDenominatorExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 5 else if D = 22 then 2 else if D = 23 ∨ D = 24 then 4 else if D = 25 then 7 else 0

def triplingClockThirtySixShallowMiddlePrice (D : ℕ) : ℕ :=
  if D = 15 ∨ D = 22 then 2 ^ 20 else if 20 ≤ D then 2 ^ 18 else 2 ^ 14

private theorem clock36Reference : ∀ D : Fin 26, 11 ≤ D.val →
    clock36LowerDenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 36 (clock36LowerDenominatorExponent D.val)
        (clock36LowerExcess D.val) (clock36LowerOffset D.val) 1 := by decide

theorem triplingClockThirtySixShallowMiddleLanding {D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 36 * v) :
    shortcutStep^[36] u = (clock36LowerOffset D + 3 ^ clock36LowerExcess D * v) /
      3 ^ clock36LowerDenominatorExponent D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (36 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock36Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock36Budget : ∀ D : Fin 26, 11 ≤ D.val →
    3 ^ D.val * triplingClockThirtySixShallowMiddlePrice D.val ≤ 2 ^ (D.val - 3 + 36) := by decide

private theorem clock36Price {d D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 36 * v) :
    triplingClockThirtySixShallowMiddlePrice D * v ≤ 2 ^ d * u := by
  have hcoeff := (clock36Budget ⟨D, by omega⟩ hmin).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 36 ≤ d + 36))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 36) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock36ShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hres : v % 4374 = 3779)
    (h15res : D = 15 → v % 39366 = 3779) (h22res : D = 22 → v % 118098 = 43145)
    (hwide : 20 ≤ D → v % 354294 = 161243) (h23res : 23 ≤ D → v % 1062882 = 161243)
    (h25res : D = 25 → v % 28697814 = 161243)
    (hprice : triplingClockThirtySixShallowMiddlePrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((clock36LowerOffset D + 3 ^ clock36LowerExcess D * v) / 3 ^ clock36LowerDenominatorExponent D) := by
  by_cases h15 : D = 15
  · subst D
    have hraw : 2 ^ 20 * v ≤ b := by
      simpa only [triplingClockThirtySixShallowMiddlePrice, true_or, ite_true] using hprice
    norm_num [clock36LowerOffset, clock36LowerExcess, clock36LowerDenominatorExponent]
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 3] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock36D15Checked (h15res rfl) hraw hbelow
  by_cases h22 : D = 22
  · subst D
    have hraw : 2 ^ 20 * v ≤ b := by
      simpa only [triplingClockThirtySixShallowMiddlePrice, or_true, ite_true] using hprice
    norm_num [clock36LowerOffset, clock36LowerExcess, clock36LowerDenominatorExponent]
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 19] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock36D22Checked (h22res rfl) hraw hbelow
  have hex : ¬ (D = 15 ∨ D = 22) := by omega
  by_cases hlate : 20 ≤ D
  · have hb : 2 ^ 18 * v ≤ b := by
      simpa only [triplingClockThirtySixShallowMiddlePrice, ite_eq_right hex, ite_eq_left hlate] using hprice
    have hy : P v ↔ P ((352 + v) / 243) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 352] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock36CommonChecked (hwide hlate) hb hbelow
    have hmid (h : 23 ≤ D) : P v ↔ P ((757 + v) / 81) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 352, Nat.add_comm v 757] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock36D23Checked (h23res h) hb hbelow
    have hend (h : D = 25) : P v ↔ P ((4969 + v) / 2187) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 352, Nat.add_comm v 4969] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock36D25Checked (h25res h) hb hbelow
    interval_cases D <;> norm_num [clock36LowerOffset, clock36LowerExcess, clock36LowerDenominatorExponent]
    all_goals first | exact hy | exact (h22 rfl).elim | exact hmid (by decide) | exact hend rfl
  have hb : 2 ^ 14 * v ≤ b := by
    simpa only [triplingClockThirtySixShallowMiddlePrice, ite_eq_right hex, ite_eq_right hlate] using hprice
  have h0 : P v ↔ P (2 + 9 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (9 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock36MixedZeroChecked hres hb hbelow
  have h1 : P v ↔ P (2 + 27 * v) := h0.trans (by
    simpa only [Nat.div_one, Nat.add_comm (9 * v) 2, Nat.add_comm (27 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock36ZeroOneChecked hres hb hbelow)
  have h2 : P v ↔ P (2 + 81 * v) := h1.trans (by
    simpa only [Nat.div_one, Nat.add_comm (27 * v) 2, Nat.add_comm (81 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock36OneTwoChecked hres hb hbelow)
  have h3 : P v ↔ P (2 + 243 * v) := h2.trans (by
    simpa only [Nat.div_one, Nat.add_comm (81 * v) 2, Nat.add_comm (243 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock36TwoThreeChecked hres hb hbelow)
  have h4 : P v ↔ P (81 * v) := h3.trans (by
    simpa only [add_zero, Nat.div_one, Nat.add_comm (243 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock36ThreeFourChecked hres hb hbelow)
  have h14 : P v ↔ P (1 + 243 * v) := h4.trans (by
    simpa [triplingMixedPhaseLabel] using
      (triplingRationalBridgePhase hp (X := v) (n := 0) (E := 5) (i := 4) hv (by decide)).symm)
  have h19 : P v ↔ P (20 + 81 * v) := h0.trans (by
    simpa only [Nat.div_one, Nat.add_comm (9 * v) 2, Nat.add_comm (81 * v) 20] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock36D19Checked hres hb hbelow)
  have hDle : D ≤ 19 := by omega
  interval_cases D <;> norm_num [clock36LowerOffset, clock36LowerExcess, clock36LowerDenominatorExponent]
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h14 | exact h19 | exact (h15 rfl).elim

theorem triplingAgreement_of_clockThirtySixShallowMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 36 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 36 * v by positivity)) hshape
  have hres : v % 4374 = 3779 :=
    triplingUpperCofactorResidue (m := 7) (r := 3779) (by omega) (by decide) hshape hv (by decide)
  have h15res (h : D = 15) : v % 39366 = 3779 :=
    triplingUpperCofactorResidue (m := 9) (r := 3779) (by omega) (by decide) hshape hv (by decide)
  have h22res (h : D = 22) : v % 118098 = 43145 :=
    triplingUpperCofactorResidue (m := 10) (r := 43145) (by omega) (by decide) hshape hv (by decide)
  have hwide (h : 20 ≤ D) : v % 354294 = 161243 :=
    triplingUpperCofactorResidue (m := 11) (r := 161243) (by omega) (by decide) hshape hv (by decide)
  have h23res (h : 23 ≤ D) : v % 1062882 = 161243 :=
    triplingUpperCofactorResidue (m := 12) (r := 161243) (by omega) (by decide) hshape hv (by decide)
  have h25res (h : D = 25) : v % 28697814 = 161243 :=
    triplingUpperCofactorResidue (m := 15) (r := 161243) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock36MiddleLabel hp (shortcutFork_halvings d u)).trans
    (clock36MiddleLabel hp (triplingClockThirtySixShallowMiddleLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 36) hphase hshape
  have hcmp := clock36ShallowComparison hp hW hDlo hDhi hv hres h15res h22res hwide h23res h25res
    (clock36Price hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingPositive_shortPairedRational
#print axioms triplingPositive_mixedOneTwo_of_twoHelpers
#print axioms triplingClockThirtySixShallowMiddleLanding
#print axioms triplingAgreement_of_clockThirtySixShallowMiddle

end CollatzConjecture
