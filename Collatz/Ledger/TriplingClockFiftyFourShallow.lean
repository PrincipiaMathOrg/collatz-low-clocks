import Collatz.Ledger.TriplingClockFiftySixShallow
import Collatz.Ledger.TriplingUpperEvenHelper

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

private def fiftyFourLowPhaseFamily : TriplingAffineCofactorFamily :=
  ⟨1458, 1295, 2 ^ 33, 27, 2, 81, 2⟩

private def fiftyFourLowPhaseChart : TriplingAffineCofactorChart :=
  ⟨0, 0, [⟨2652183, 12, 0, 4, false, 0, 11, true⟩], (11, 0)⟩

private theorem fiftyFourLowPhaseChart_checked :
    fiftyFourLowPhaseChart.checked fiftyFourLowPhaseFamily = true := by decide

/-- One cheaper affine comparison joins positive phase three to phase five
on the full forced cofactor progression. -/
theorem triplingClock54_lowPositivePhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 1458 = 1295) (hraw : 2 ^ 33 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 27 * v) := by
  have hv : Odd v :=
    Nat.odd_iff.mpr (by rw [← Nat.mod_mod_of_dvd v (by decide : 2 ∣ 1458), hres])
  have hunit : v % 3 ≠ 0 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 1458), hres]
    decide
  have hentry : P (27 * v + 2) ↔ P (81 * v + 2) :=
    triplingAgreement_of_affineCofactorChart hp hW fiftyFourLowPhaseChart_checked hres
      (Nat.mod_one _).symm hraw hbelow
  have hphase := triplingAgreement_of_pricedPositiveLanding hp hW (R := 2) (E := 4)
    hv hunit (Or.inr rfl) (by decide) (le_refl (2 ^ 33)) (by decide) hraw hbelow
  rw [show (3 : ℕ) ^ 4 = 81 by decide, Nat.add_comm] at hphase
  simpa only [Nat.add_comm] using hphase.trans hentry.symm

/-- The smallest shared powers of two used to fund the whole shallow
clock-54 comparison chain. -/
def triplingClockFiftyFourShallowPrice (D : ℕ) : ℕ :=
  if D = 15 then 2 ^ 34 else if D ≤ 17 then 2 ^ 37 else if D ≤ 19 then 2 ^ 38 else 2 ^ 33

private structure FiftyFourShallowRow (D : ℕ) where
  offset : ℕ
  exponent : ℕ
  offsetCases : offset = 1 ∨ offset = 2
  phase :
    (4 ≤ triplingPositiveLandingPhaseIndex offset exponent ∧
      1048576 * triplingPositiveSmallPhaseBase 1
        (triplingPositiveLandingPhaseIndex offset exponent - 1) <
          triplingClockFiftyFourShallowPrice D) ∨ (offset = 2 ∧ exponent = 3)
  destination :
    (shortcutRationalNumeratorStep ((3 : ℤ) ^ D))^[54] 1 = 3 ^ D * (offset : ℤ)
  odds : shortcutRationalOddCount ((3 : ℤ) ^ D) 54 1 = D + exponent

private theorem fiftyFourShallowRow {D : ℕ} (hlo : 15 ≤ D) (hhi : D ≤ 25) :
    Nonempty (FiftyFourShallowRow D) := by
  interval_cases D
  · exact ⟨⟨2, 9, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨2, 11, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨2, 11, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨2, 12, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 11, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨2, 3, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨2, 3, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 7, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨2, 4, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨2, 4, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨2, 3, by decide, by decide, by decide, by decide⟩⟩

private theorem fiftyFourShallowPrice {d D u v : ℕ} (hDlo : 15 ≤ D) (hDhi : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 54 * v) :
    triplingClockFiftyFourShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed : 3 ^ D * triplingClockFiftyFourShallowPrice D ≤ 2 ^ (D + 51) := by
    interval_cases D <;> decide
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D + 51 ≤ d + 54))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 54) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem fiftyFourShallowResidue {D u v : ℕ} (hD : 6 ≤ D)
    (hshape : 3 ^ D * u = 1 + 2 ^ 54 * v) (hv : Odd v) : v % 1458 = 1295 := by
  have hd : (729 : ℕ) ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hm : Nat.ModEq 729 (1 + 2 ^ 54 * v) (1 + 2 ^ 54 * 1295) := by
    change (1 + 2 ^ 54 * v) % 729 = (1 + 2 ^ 54 * 1295) % 729
    rw [← hshape, Nat.mod_eq_zero_of_dvd hd]
    decide
  have hmod := (Nat.ModEq.add_left_cancel' 1 hm).cancel_left_of_coprime
    ((by decide : Nat.Coprime 729 2).pow_right 54)
  have hOdd : Nat.ModEq 2 v 1295 := Nat.odd_iff.mp hv
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 729)).mp ⟨hOdd, hmod⟩

private theorem fiftyFourShallowLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {clock x y : ℕ} (h : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The ordinary positive window and the affine phase-three entry cover
every shallow phase at clock 54 that exceeds the earlier cutoff. -/
theorem triplingAgreement_of_clockFiftyFourShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 15 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 54 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 54 * v by positivity)) hshape
  have hres := fiftyFourShallowResidue (by omega : 6 ≤ D) hshape hv
  have hunit : v % 3 ≠ 0 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 1458), hres]
    decide
  obtain ⟨row⟩ := fiftyFourShallowRow hDlo hDhi
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (54 + 0 : ℕ) * (v : ℤ) := by
    exact_mod_cast hshape
  have hlanding : shortcutStep^[54] u = row.offset + 3 ^ row.exponent * v := by
    simpa only [pow_zero, one_mul] using
      (triplingRationalReplay_scaled (m := D) (k := 0) (g := 54) (E := row.exponent)
        (A := row.offset) (by omega) hx (by simpa only [Nat.sub_zero] using row.destination)
        (by simpa only [Nat.sub_zero] using row.odds))
  have hmin : 2 ^ 33 ≤ triplingClockFiftyFourShallowPrice D := by
    unfold triplingClockFiftyFourShallowPrice
    split_ifs <;> decide
  have hbudget := fiftyFourShallowPrice hDlo hDhi hphase hshape
  have hcore : P v ↔ P (row.offset + 3 ^ row.exponent * v) := by
    rcases row.phase with ⟨hindex, hcoefficient⟩ | ⟨hoffset, hexponent⟩
    · exact triplingAgreement_of_pricedPositiveLanding hp hW hv hunit row.offsetCases hindex
        hmin hcoefficient hbudget hbelow
    · rw [hoffset, hexponent, show (3 : ℕ) ^ 3 = 27 by decide]
      exact triplingClock54_lowPositivePhase hp hW hres
        ((Nat.mul_le_mul_right v hmin).trans hbudget) hbelow
  have hlow := (fiftyFourShallowLabel hp (shortcutFork_halvings d u)).trans
    (fiftyFourShallowLabel hp hlanding)
  have hhigh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 54) hphase hshape
  exact hlow.trans (hcore.symm.trans hhigh.symm)

private theorem fiftyFourEarlierCutoffs : ∀ D : Fin 15, ∀ phase : Bool, 5 ≤ D.val →
    triplingUpperEvenHelperThreshold (D.val - 3 + phase.toNat) D.val ≤ 54 := by decide

/-- The earlier even-helper return covers all smaller positive shallow
phases at this clock. -/
theorem triplingClockFiftyFourShallowPhaseLo_of_short {d D : ℕ}
    (hD5 : 5 ≤ D) (hphase : D = d + 2 ∨ D = d + 3)
    (hshort : 54 < triplingUpperEvenHelperThreshold d D) : 15 ≤ D := by
  by_contra! h
  rcases hphase with hphase | hphase
  · have hd : D - 3 + true.toNat = d := by simp; omega
    have hb := fiftyFourEarlierCutoffs ⟨D, h⟩ true hD5
    change triplingUpperEvenHelperThreshold (D - 3 + true.toNat) D ≤ 54 at hb
    rw [hd] at hb
    exact (not_lt_of_ge hb) hshort
  · have hd : D - 3 + false.toNat = d := by simp; omega
    have hb := fiftyFourEarlierCutoffs ⟨D, h⟩ false hD5
    change triplingUpperEvenHelperThreshold (D - 3 + false.toNat) D ≤ 54 at hb
    rw [hd] at hb
    exact (not_lt_of_ge hb) hshort

#print axioms triplingClock54_lowPositivePhase
#print axioms triplingAgreement_of_clockFiftyFourShallow
#print axioms triplingClockFiftyFourShallowPhaseLo_of_short

end CollatzConjecture
