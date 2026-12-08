import Collatz.Ledger.TriplingClockTwentyEightShallowMiddle

namespace CollatzConjecture

open Function

set_option maxRecDepth 20000
set_option maxHeartbeats 700000

private theorem clock27MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private def clock27FortySevenStep : EarlySignedStep :=
  ⟨121347, 8, 0, 2, true, 1, 8, false⟩

private theorem clock27ThirdChecked :
    earlySignedCheck ⟨25597, 39366⟩ (triplingDividedCofactorArm 25597 39366 1 2 3)
      0 (7, 0) (triplingDividedCofactorArm 25597 39366 1 0 1)
      [clock27FortySevenStep] = true := by decide

private theorem clock27SharedSignedPrefixChecked :
    earlySignedCheck ⟨25597, 39366⟩ (triplingDividedCofactorArm 25597 39366 1 11 6)
      0 (7, 0) (triplingDividedCofactorArm 25597 39366 1 0 1)
      [clock27FortySevenStep, ⟨60678, 7, 0, 2, true, 8, 7, false⟩] = true := by decide

/-- The signed references -47/243 and 98/243 give a two-comparison
entry to the same divided cofactor used by both clock-27 return paths. -/
theorem triplingAgreement_of_clockTwentySevenCofactorPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 39366 = 25597) (hprice : v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P ((11 + v) / 6) := by
  simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 11] using
    triplingAgreement_of_dividedAffineCofactorPath hp hW (price := 1) (a := 1) (A := 0) (q := 1)
      (c := 1) (C := 11) (Q := 6) (by decide) (by decide)
      (by decide) (by decide) clock27SharedSignedPrefixChecked
      hres (by simpa only [one_mul] using hprice) hbelow

private theorem clock27CofactorChecked :
    earlySignedCheck ⟨38395, 59049⟩ (triplingDividedCofactorArm 25597 39366 3 2 1)
      0 (11, 1) (triplingDividedCofactorArm 25597 39366 1 11 6)
      [⟨970812, 11, 0, 3, false, 0, 11, false⟩] = true := by decide

/-- Three light comparisons close the entire clock-27 cofactor progression
at a raw target budget of three halves of the cofactor. -/
theorem triplingAgreement_of_clockTwentySevenCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 39366 = 25597) (hprice : 3 * v ≤ 2 * b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 3 * v) := by
  let j := v / 39366
  have hv : v = 25597 + 39366 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hb : (⟨38395, 59049⟩ : EarlySignedAffine).value j ≤ b := by
    change 38395 + 59049 * j ≤ b
    rw [hv] at hprice
    omega
  have hl : (11 + v) / 6 = 4268 + 6561 * j := by rw [hv]; omega
  have hr : 2 + 3 * v = 76793 + 118098 * j := by rw [hv]; ring
  have h := earlySignedCheck_sound hp hW clock27CofactorChecked j hb hbelow
  change P (4268 + 6561 * j) ↔ P (76793 + 118098 * j) at h
  rw [← hl, ← hr] at h
  exact (triplingAgreement_of_clockTwentySevenCofactorPrefix hp hW hres (by omega) hbelow).trans h

/-- The twelve-bit drop has the same positive mixed landing for either
phase at clock 27. The cofactor price is independent of the original depth. -/
theorem triplingAgreement_of_clockTwentySevenDepthDropPriced {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 13 ≤ d) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 27 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : 3 * v ≤ 2 * (2 ^ d * u)) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hr : v % 39366 = 25597 :=
    triplingUpperCofactorResidue (m := 9) (r := 25597) (by omega) (by decide) hshape hv (by decide)
  have h := triplingAgreement_of_clockTwentySevenCofactor hp hW hr hprice hbelow
  exact triplingAgreement_of_twelveBitScaledClockReturn hp hW hd hmax hphase (by decide)
    (k := 0) (E := 1) (A := 2) (by decide) hshape (by decide) (by decide)
    (by simpa only [pow_zero, pow_one, Nat.div_one] using h.symm) hadm hbelow

private theorem clock27PlusOneChecked :
    earlySignedCheck ⟨2 ^ 12 * 3727, 2 ^ 12 * 4374⟩ (triplingDividedCofactorArm 3727 4374 1 1 1)
      0 (15, 1) (triplingDividedCofactorArm 3727 4374 1 0 1)
      [⟨159033, 8, 0, 1, true, 1, 8, false⟩,
       ⟨1272270, 11, 0, 1, false, 8, 11, false⟩,
       ⟨325700946, 19, 0, 3, false, 11, 19, false⟩,
       ⟨20356380, 15, 0, 3, true, 19, 15, false⟩] = true := by decide

private theorem clock27D15Checked :
    earlySignedCheck ⟨1 * 1245943, 1 * 3188646⟩ (triplingDividedCofactorArm 1245943 3188646 1 404 243)
      0 (10, 1) (triplingDividedCofactorArm 1245943 3188646 1 11 6)
      [⟨291690, 10, 0, 2, true, 0, 10, false⟩] = true := by decide

private def clock27LowerOffset (D : ℕ) : ℕ :=
  if D = 15 then 404 else if D = 13 then 1 else 2

private def clock27LowerExcess (D : ℕ) : ℕ :=
  if D = 14 then 1 else 0

private def clock27LowerDenominatorExponent (D : ℕ) : ℕ :=
  if D ≤ 12 then 1 else if D = 15 then 5 else 0

def triplingClockTwentySevenShallowMiddlePrice (D : ℕ) : ℕ :=
  if D = 13 then 2 ^ 12 else 2

private theorem clock27Reference : ∀ D : Fin 16, 11 ≤ D.val →
    clock27LowerDenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 27 (clock27LowerDenominatorExponent D.val)
        (clock27LowerExcess D.val) (clock27LowerOffset D.val) 1 := by decide

theorem triplingClockTwentySevenShallowMiddleLanding {D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 15)
    (hshape : 3 ^ D * u = 1 + 2 ^ 27 * v) :
    shortcutStep^[27] u = (clock27LowerOffset D + 3 ^ clock27LowerExcess D * v) /
      3 ^ clock27LowerDenominatorExponent D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (27 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock27Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock27Budget : ∀ D : Fin 26, 11 ≤ D.val →
    2 ≤ triplingClockTwentySevenShallowMiddlePrice D.val ∧
    3 ^ D.val * triplingClockTwentySevenShallowMiddlePrice D.val ≤ 2 ^ (D.val - 3 + 27) := by decide

private theorem clock27Price {d D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 27 * v) :
    triplingClockTwentySevenShallowMiddlePrice D * v ≤ 2 ^ d * u := by
  have hcoeff := (clock27Budget ⟨D, by omega⟩ hmin).2.trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 27 ≤ d + 27))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 27) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock27MiddleComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 15) (h9 : v % 39366 = 25597)
    (h13res : D = 15 → v % 3188646 = 1245943) (hprice : triplingClockTwentySevenShallowMiddlePrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((clock27LowerOffset D + 3 ^ clock27LowerExcess D * v) / 3 ^ clock27LowerDenominatorExponent D) := by
  have h2 : 2 * v ≤ b := (Nat.mul_le_mul_right v (clock27Budget ⟨D, by omega⟩ hlo).1).trans hprice
  have hraw : v ≤ b := by omega
  have h7 : v % 4374 = 3727 := by rw [← Nat.mod_mod_of_dvd v (by decide : 4374 ∣ 39366), h9]
  have h11 : P v ↔ P ((2 + v) / 3) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (price := 1) (a := 1) (A := 0) (q := 1)
        (c := 1) (C := 2) (Q := 3) (by decide) (by decide)
        (by decide) (by decide) clock27ThirdChecked
        h9 (by simpa only [one_mul] using hraw) hbelow
  have h13 (h : D = 13) : P v ↔ P (1 + v) := by
    have hb : 2 ^ 12 * v ≤ b := by simpa only [h, triplingClockTwentySevenShallowMiddlePrice, ite_true] using hprice
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 1] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock27PlusOneChecked h7 hb hbelow
  have h14 := triplingAgreement_of_clockTwentySevenCofactor hp hW h9 (by omega) hbelow
  have h15 (h : D = 15) : P v ↔ P ((404 + v) / 243) := by
    refine (triplingAgreement_of_clockTwentySevenCofactorPrefix hp hW h9 hraw hbelow).trans ?_
    simpa only [one_mul, Nat.add_comm v 11, Nat.add_comm v 404] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (price := 1) (r := 1245943) (s := 3188646)
        (a := 1) (A := 11) (q := 6)
        (c := 1) (C := 404) (Q := 243) (by decide) (by decide)
        (by decide) (by decide) clock27D15Checked
        (h13res h) (by simpa only [one_mul] using hraw) hbelow
  interval_cases D <;> norm_num [clock27LowerOffset, clock27LowerExcess, clock27LowerDenominatorExponent]
  all_goals first | exact h11 | exact h13 rfl | exact h14 | exact h15 rfl

theorem triplingAgreement_of_clockTwentySevenShallowMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 27 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hb := clock27Price hDlo hDhi hphase hshape
  by_cases hd : 13 ≤ d
  · have h2 : 2 * v ≤ 2 ^ d * u :=
      (Nat.mul_le_mul_right v (clock27Budget ⟨D, by omega⟩ hDlo).1).trans hb
    exact triplingAgreement_of_clockTwentySevenDepthDropPriced hp hW hd (by omega) hphase
      hshape hv hadm (by omega) hbelow
  have hDmax : D ≤ 15 := by omega
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 27 * v by positivity)) hshape
  have h9 : v % 39366 = 25597 :=
    triplingUpperCofactorResidue (m := 9) (r := 25597) (by omega) (by decide) hshape hv (by decide)
  have h13res (h : D = 15) : v % 3188646 = 1245943 :=
    triplingUpperCofactorResidue (m := 13) (r := 1245943) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock27MiddleLabel hp (shortcutFork_halvings d u)).trans
    (clock27MiddleLabel hp (triplingClockTwentySevenShallowMiddleLanding hDlo hDmax hshape))
  have hcmp := clock27MiddleComparison hp hW hDlo hDmax h9 h13res hb hbelow
  exact hl.trans (hcmp.symm.trans (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 27) hphase hshape).symm)

#print axioms triplingAgreement_of_clockTwentySevenCofactorPrefix
#print axioms triplingAgreement_of_clockTwentySevenCofactor
#print axioms triplingAgreement_of_clockTwentySevenDepthDropPriced
#print axioms triplingClockTwentySevenShallowMiddleLanding
#print axioms triplingAgreement_of_clockTwentySevenShallowMiddle

end CollatzConjecture
