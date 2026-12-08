import Collatz.Ledger.TriplingAffineCofactorCharts
import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def clock49LowFamily (multiplier offset : ℕ) : TriplingAffineCofactorFamily :=
  ⟨13122, 8635, 2 ^ 25, 1, 0, multiplier, offset⟩

private def clock49LowFirst : EarlySignedStep :=
  ⟨15719508, 15, 0, 4, true, 0, 14, true⟩

private theorem clock49LowFiveChecked :
    (⟨0, 0, [clock49LowFirst], (14, 0)⟩ :
      TriplingAffineCofactorChart).checked (clock49LowFamily 3 5) = true := by decide

private theorem clock49LowOneChecked :
    (⟨0, 0, [clock49LowFirst, ⟨15720966, 15, 0, 4, true, 9, 9, true⟩], (14, 0)⟩ :
      TriplingAffineCofactorChart).checked (clock49LowFamily 1 1) = true := by decide

/-- Two full-cap affine comparisons cover both low positive landings at clock 49. -/
theorem triplingClock49_lowComparisons {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 13122 = 8635) (hraw : 2 ^ 25 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : (P v ↔ P (5 + 3 * v)) ∧ (P v ↔ P (1 + v)) := by
  constructor
  · simpa only [clock49LowFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock49LowFiveChecked
        hres (Nat.mod_one _).symm hraw hbelow
  · simpa only [clock49LowFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock49LowOneChecked
        hres (Nat.mod_one _).symm hraw hbelow

private theorem clock49LowLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {g x y : ℕ} (h : shortcutStep^[g] x = y) : P x ↔ P y := by
  subst y
  induction g with
  | zero => rfl
  | succ g ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The three remaining low references land at either `5 + 3*v` or `1 + v`. -/
theorem triplingClock49_lowLanding {D u v : ℕ} (hD : D = 20 ∨ D = 21 ∨ D = 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 49 * v) :
    shortcutStep^[49] u = if D = 25 then 1 + v else 5 + 3 * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (49 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  by_cases h25 : D = 25
  · have hcert : TriplingScaledClockReplay D 49 0 0 1 1 := by subst D; decide
    have h := triplingRationalReplay_scaled (m := D) (k := 0) (E := 0) (A := 1)
      (by omega) hx hcert.1 hcert.2
    simpa only [pow_zero, one_mul, ite_eq_left h25] using h
  · have hcert : TriplingScaledClockReplay D 49 0 1 5 1 := by
      rcases (show D = 20 ∨ D = 21 by omega) with rfl | rfl <;> decide
    have h := triplingRationalReplay_scaled (m := D) (k := 0) (E := 1) (A := 5)
      (by omega) hx hcert.1 hcert.2
    simpa only [pow_zero, pow_one, one_mul, ite_eq_right h25] using h

private theorem clock49LowFunding {d D u v : ℕ} (hD : D = 20 ∨ D = 21 ∨ D = 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 49 * v) :
    2 ^ 25 * v ≤ 2 ^ d * u := by
  have hfixed : (3 : ℕ) ^ D * 2 ^ 25 ≤ 2 ^ (D + 46) := by
    rcases hD with rfl | rfl | rfl <;> decide
  have hcoef : (3 : ℕ) ^ D * 2 ^ 25 ≤ 2 ^ (d + 49) :=
    hfixed.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 49) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

/-- The low clock-49 cases D = 20, 21 and 25 close under the usual strict induction hypothesis. -/
theorem triplingAgreement_of_clockFortyNineLow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hD : D = 20 ∨ D = 21 ∨ D = 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 49 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 49 * v by positivity)) hshape
  have hres : v % 13122 = 8635 :=
    triplingUpperCofactorResidue (m := 8) (r := 8635) (by omega) (by decide) hshape hv (by decide)
  obtain ⟨hfive, hone⟩ := triplingClock49_lowComparisons hp hW hres (clock49LowFunding hD hphase hshape) hbelow
  have hland := triplingClock49_lowLanding hD hshape
  have hlow := (clock49LowLabel hp (shortcutFork_halvings d u)).trans (clock49LowLabel hp hland)
  have hhigh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 49) hphase hshape
  have hcore : P v ↔ P (if D = 25 then 1 + v else 5 + 3 * v) := by
    by_cases h25 : D = 25
    · rwa [ite_eq_left h25]
    · rwa [ite_eq_right h25]
  exact hlow.trans (hcore.symm.trans hhigh.symm)

#print axioms triplingClock49_lowComparisons
#print axioms triplingClock49_lowLanding
#print axioms triplingAgreement_of_clockFortyNineLow

end CollatzConjecture
