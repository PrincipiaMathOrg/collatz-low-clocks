import Collatz.Ledger.TriplingClockFortyThreeShallow

namespace CollatzConjecture

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def triplingClockFortyLateShallowOffset (D : ℕ) : ℕ :=
  if D = 19 then 4 else if D ≤ 21 then 22 else if D = 22 then 5 else if D ≤ 24 then 49 else 427

def triplingClockFortyLateShallowExponent (D : ℕ) : ℕ :=
  if D = 19 then 5 else if D = 22 then 1 else 0

def triplingClockFortyLateShallowDivisor (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 243 else if D = 23 ∨ D = 24 then 27 else if D = 25 then 81 else 1

def triplingClockFortyLateShallowPrice (D : ℕ) : ℕ :=
  if D = 19 then 55 * 2 ^ 20 else if D = 22 then 9 * 2 ^ 20 else
    if D = 23 ∨ D = 24 then 2 ^ 22 else 2 ^ 18

private def clock40LateCommonFirst : EarlySignedStep := ⟨199, 0, 0, 0, true, 1, 0, true⟩

private def clock40LateCommonPath : List EarlySignedStep :=
  [clock40LateCommonFirst, ⟨3186, 4, 0, 3, true, 0, 4, true⟩, ⟨810, 2, 0, 4, true, 2, 0, true⟩]

private theorem clock40LateCommonChecked :
    earlySignedCheck ⟨2 ^ 18 * 1193, 2 ^ 18 * 4374⟩ (triplingDividedCofactorArm 1193 4374 1 22 243)
      0 (1, 0) (triplingDividedCofactorArm 1193 4374 1 0 1) clock40LateCommonPath = true := by decide

private theorem clock40LateCommon {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 1193) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P ((v + 22) / 243) := by
  simpa only [one_mul, add_zero, Nat.div_one] using
    triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
      clock40LateCommonChecked hr hprice hbelow

private def clock40LateNineteen : TriplingAffineCofactorFamily := ⟨4374, 1193, 55 * 2 ^ 20, 1, 0, 243, 4⟩

private theorem clock40LateNineteenChecked :
    (⟨0, 0, [⟨3257685, 14, 0, 3, true, 0, 13, false⟩, ⟨64423, 2, 4, 0, false, 12, 0, true⟩], (1, 0)⟩ :
      TriplingAffineCofactorChart).checked clock40LateNineteen = true := by decide

private theorem clock40LateAtNineteen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 1193) (hprice : (55 * 2 ^ 20) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (243 * v + 4) := by
  simpa only [clock40LateNineteen, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock40LateNineteenChecked hr (Nat.mod_one _).symm hprice hbelow

private def clock40LateTwentyTwo : TriplingAffineCofactorFamily := ⟨4374, 1193, 9 * 2 ^ 20, 1, 0, 3, 5⟩

private theorem clock40LateTwentyTwoChecked :
    (⟨0, 0, [clock40LateCommonFirst, ⟨815103, 12, 0, 4, true, 0, 12, true⟩,
      ⟨5374, 0, 3, 0, false, 12, 0, true⟩, ⟨50952, 8, 0, 1, true, 0, 8, false⟩], (7, 0)⟩ :
      TriplingAffineCofactorChart).checked clock40LateTwentyTwo = true := by decide

private theorem clock40LateAtTwentyTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 1193) (hprice : (9 * 2 ^ 20) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 * v + 5) := by
  simpa only [clock40LateTwentyTwo, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock40LateTwentyTwoChecked hr (Nat.mod_one _).symm hprice hbelow

private def clock40LateNine : TriplingAffineCofactorFamily := ⟨1458, 725, 2 ^ 29, 1, 0, 9, 1⟩

private theorem clock40LateNineChecked :
    (⟨0, 0, [⟨23756733, 16, 0, 4, true, 0, 15, true⟩, ⟨92802, 8, 0, 1, true, 11, 3, false⟩,
      ⟨92809, 8, 0, 0, true, 7, 7, true⟩, ⟨46405, 7, 0, 0, true, 3, 2, true⟩], (6, 0)⟩ :
      TriplingAffineCofactorChart).checked clock40LateNine = true := by decide

private theorem clock40LateFromNine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b y : ℕ} (hr : y % 1458 = 725) (hprice : 2 ^ 29 * y ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P y ↔ P (9 * y + 1) := by
  simpa only [clock40LateNine, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock40LateNineChecked hr (Nat.mod_one _).symm hprice hbelow

private def clock40LateThree : TriplingAffineCofactorFamily := ⟨13122, 9473, 2 ^ 23, 1, 0, 3, 5⟩

private theorem clock40LateThreeChecked :
    (⟨0, 0, [⟨4311387, 13, 0, 4, true, 1, 13, true⟩, ⟨2155734, 12, 0, 4, true, 4, 3, true⟩], (11, 0)⟩ :
      TriplingAffineCofactorChart).checked clock40LateThree = true := by decide

private theorem clock40LateFromThree {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b y : ℕ} (hr : y % 13122 = 9473) (hprice : 2 ^ 23 * y ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P y ↔ P (3 * y + 5) := by
  simpa only [clock40LateThree, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock40LateThreeChecked hr (Nat.mod_one _).symm hprice hbelow

private theorem clock40LateDivideResidue {m r v : ℕ} (hr : 22 ≤ 243 * r)
    (hv : v % (243 * m) = 243 * r - 22) : ((v + 22) / 243) % m = r % m := by
  let j := v / (243 * m)
  have hx : v = (243 * r - 22) + (243 * m) * j := by
    rw [← hv]
    exact (Nat.mod_add_div _ _).symm
  have he : v + 22 = 243 * (r + m * j) := by
    calc
      _ = (243 * r - 22) + 22 + (243 * m) * j := by rw [hx]; ac_rfl
      _ = _ := by rw [Nat.sub_add_cancel hr, Nat.mul_add, mul_assoc]
  rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < (243 : ℕ)), Nat.add_mul_mod_self_left]

private theorem clock40LateBudgetCheck : ∀ D : Fin 26, 19 ≤ D.val →
    3 ^ D.val * triplingClockFortyLateShallowPrice D.val ≤ 2 ^ (D.val - 3 + 40) := by decide

theorem triplingClockFortyLateShallowBudget {d D u v : ℕ} (hlo : 19 ≤ D) (hhi : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 40 * v) :
    triplingClockFortyLateShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock40LateBudgetCheck ⟨D, by omega⟩ hlo
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 40 ≤ d + 40))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 40) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

/-- Five late shallow phases use the same three paid comparisons to
`(v+22)/243`, before selecting one of two affordable continuations. -/
theorem triplingClockFortyLateShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b D u v : ℕ} (hlo : 19 ≤ D) (hhi : D ≤ 25) (hshape : 3 ^ D * u = 1 + 2 ^ 40 * v)
    (hv : Odd v) (hprice : triplingClockFortyLateShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((triplingClockFortyLateShallowOffset D + 3 ^ triplingClockFortyLateShallowExponent D * v) /
      triplingClockFortyLateShallowDivisor D) := by
  have hres : v % 4374 = 1193 :=
    triplingUpperCofactorResidue (m := 7) (r := 1193) (by omega) (by decide) hshape hv (by decide)
  by_cases h19 : D = 19
  · subst D
    have h := clock40LateAtNineteen hp hW hres (by simpa [triplingClockFortyLateShallowPrice] using hprice) hbelow
    simpa [triplingClockFortyLateShallowOffset, triplingClockFortyLateShallowExponent,
      triplingClockFortyLateShallowDivisor, Nat.add_comm] using h
  by_cases h22 : D = 22
  · subst D
    have h := clock40LateAtTwentyTwo hp hW hres (by simpa [triplingClockFortyLateShallowPrice] using hprice) hbelow
    simpa [triplingClockFortyLateShallowOffset, triplingClockFortyLateShallowExponent,
      triplingClockFortyLateShallowDivisor, Nat.add_comm] using h
  let y := (v + 22) / 243
  have h23 : D = 23 ∨ D = 24 ∨ D = 25 ∨ D = 20 ∨ D = 21 := by omega
  have hmin : 2 ^ 18 ≤ triplingClockFortyLateShallowPrice D := by
    rcases h23 with rfl | rfl | rfl | rfl | rfl <;> decide
  have hprefix : P v ↔ P y := clock40LateCommon hp hW hres
    ((Nat.mul_le_mul_right v hmin).trans hprice) hbelow
  have hcurve : v = 1193 + 4374 * (v / 4374) := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hy : y = 5 + 18 * (v / 4374) := by
    have h : (v + 22) / 243 = (1193 + 4374 * (v / 4374) + 22) / 243 :=
      congrArg (fun z : ℕ => (z + 22) / 243) hcurve
    dsimp [y]
    omega
  have hvy : 243 * y = 22 + v := by omega
  have hbound : 238 * y ≤ v := by omega
  have hmid (h : D = 23 ∨ D = 24) : P v ↔ P ((v + 49) / 27) := by
    have hwide : v % 354294 = 176153 :=
      triplingUpperCofactorResidue (m := 11) (r := 176153) (by omega) (by decide) hshape hv (by decide)
    have hresY : y % 1458 = 725 := by
      exact clock40LateDivideResidue (m := 1458) (r := 725) (by decide) hwide
    have hpriceV : 2 ^ 22 * v ≤ b := by
      simpa only [triplingClockFortyLateShallowPrice, ite_eq_right h19, ite_eq_right h22, ite_eq_left h] using hprice
    have hpriceY : 2 ^ 29 * y ≤ b := calc
      _ ≤ (2 ^ 22 * 238) * y := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 2 ^ 22 * v := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbound
      _ ≤ _ := hpriceV
    have hlast := clock40LateFromNine hp hW hresY hpriceY hbelow
    rw [show 9 * y + 1 = (v + 49) / 27 by omega] at hlast
    exact hprefix.trans hlast
  have hlast (h : D = 25) : P v ↔ P ((v + 427) / 81) := by
    have hwide : v % 3188646 = 2301917 :=
      triplingUpperCofactorResidue (m := 13) (r := 2301917) (by omega) (by decide) hshape hv (by decide)
    have hresY : y % 13122 = 9473 := by
      exact clock40LateDivideResidue (m := 13122) (r := 9473) (by decide) hwide
    have hpriceY : 2 ^ 23 * y ≤ b := calc
      _ ≤ (2 ^ 18 * 238) * y := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 2 ^ 18 * v := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbound
      _ ≤ _ := (Nat.mul_le_mul_right v hmin).trans hprice
    have hfinish := clock40LateFromThree hp hW hresY hpriceY hbelow
    rw [show 3 * y + 5 = (v + 427) / 81 by omega] at hfinish
    exact hprefix.trans hfinish
  rcases h23 with rfl | rfl | rfl | rfl | rfl <;>
    simp [triplingClockFortyLateShallowOffset, triplingClockFortyLateShallowExponent,
      triplingClockFortyLateShallowDivisor, Nat.add_comm]
  all_goals first | exact hmid (by decide) | exact hlast rfl | exact hprefix

#print axioms triplingClockFortyLateShallowBudget
#print axioms triplingClockFortyLateShallowComparison

end CollatzConjecture
