import Collatz.Ledger.TriplingClockSixtyOneReturn
import Collatz.Ledger.TriplingOddNineBudget
import Collatz.Ledger.TriplingPositiveClockOffset

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

/-- Flatten the pure and shifted positive phases associated with an affine
landing `R + 3 ^ E * v`. -/
def triplingPositiveLandingPhaseIndex (R E : ℕ) : ℕ :=
  if R = 1 then 2 * (E - 1) else 2 * (E - 2) + 1

private theorem fiftyFiveSixPhaseLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {v R E : ℕ} (hv : Odd v) (hR : R = 1 ∨ R = 2) (hz : 4 ≤ triplingPositiveLandingPhaseIndex R E) :
    P (R + 3 ^ E * v) ↔ P (triplingMixedPhaseLabel v
      (triplingPositiveLandingPhaseIndex R E / 2) (triplingPositiveLandingPhaseIndex R E % 2)) := by
  rcases hR with rfl | rfl
  · change 4 ≤ 2 * (E - 1) at hz
    change P (1 + 3 ^ E * v) ↔ P (triplingMixedPhaseLabel v
      ((2 * (E - 1)) / 2) ((2 * (E - 1)) % 2))
    rw [show (2 * (E - 1)) / 2 = E - 1 by omega, show (2 * (E - 1)) % 2 = 0 by omega]
    simpa only [pow_zero, one_mul, Nat.zero_mod] using
      (triplingRationalBridgePhase hp (n := 0) (E := E) (i := E - 1) hv (by omega))
  · change 4 ≤ 2 * (E - 2) + 1 at hz
    change P (2 + 3 ^ E * v) ↔ P (triplingMixedPhaseLabel v
      ((2 * (E - 2) + 1) / 2) ((2 * (E - 2) + 1) % 2))
    rw [show (2 * (E - 2) + 1) / 2 = E - 2 by omega,
      show (2 * (E - 2) + 1) % 2 = 1 by omega]
    change P (2 + 3 ^ E * v) ↔ P (2 + 3 ^ (E - 2 + 2) * v)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ E)]

private theorem fiftyFiveSixPhaseBase_le {v : ℕ} (hv : 0 < v) (k : ℕ) :
    triplingPositiveSmallPhaseBase v k ≤ triplingPositiveSmallPhaseBase 1 k * v := by
  unfold triplingPositiveSmallPhaseBase
  rw [mul_one, add_mul, one_mul, mul_assoc]
  exact Nat.add_le_add hv le_rfl

/-- An exact full-cap coefficient funds odd-unit agreement with a positive
landing. Index four uses the ninefold comparison directly. -/
theorem triplingAgreement_of_pricedPositiveLanding {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v R E price : ℕ} (hv : Odd v) (hunit : v % 3 ≠ 0) (hR : R = 1 ∨ R = 2)
    (hindex : 4 ≤ triplingPositiveLandingPhaseIndex R E) (hmin : 2 ^ 33 ≤ price)
    (hcoefficient : 1048576 * triplingPositiveSmallPhaseBase 1
      (triplingPositiveLandingPhaseIndex R E - 1) < price)
    (hbudget : price * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (R + 3 ^ E * v) := by
  let z := triplingPositiveLandingPhaseIndex R E
  have hnine := triplingOddNine_of_unitWithBudget hp hW hv hunit
    ((Nat.mul_le_mul_right v hmin).trans hbudget) hbelow
  have hwin : P (9 * v) ↔ P (triplingMixedPhaseLabel v (z / 2) (z % 2)) := by
    by_cases h4 : z = 4
    · rw [h4]
      rfl
    have hphasePrice : 1048576 * triplingPositiveSmallPhaseBase v (z - 1) < W b := by
      calc
        _ ≤ 1048576 * (triplingPositiveSmallPhaseBase 1 (z - 1) * v) :=
          Nat.mul_le_mul_left _ (fiftyFiveSixPhaseBase_le hv.pos _)
        _ = (1048576 * triplingPositiveSmallPhaseBase 1 (z - 1)) * v := by ring
        _ < price * v := Nat.mul_lt_mul_of_pos_right hcoefficient hv.pos
        _ ≤ b := hbudget
        _ ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)
    have hz : 4 < z := lt_of_le_of_ne hindex (Ne.symm h4)
    exact triplingPositive_smallPhaseCapWindow hp hW.2.1 hv (a := 4) (z := z)
      (by decide) hz hphasePrice hbelow
  exact hnine.symm.trans (hwin.trans (fiftyFiveSixPhaseLabel hp hv hR hindex).symm)

/-- The two larger exponents in the shallow band are funded at a higher
cofactor price. -/
def triplingClockFiftyFiveSixShallowPrice (D : ℕ) : ℕ := if D ≤ 19 then 2 ^ 40 else 2 ^ 36

private def fiftyFiveSixExponent (j R E : ℕ) : ℕ := E + if R = 1 then j else 0

private def fiftyFiveSixSuffixFits (D A E : ℕ) : Prop :=
  ∀ j : Fin 2,
    let R := shortcutStep^[j.val] A
    let F := fiftyFiveSixExponent j.val A E
    let z := triplingPositiveLandingPhaseIndex R F
    (R = 1 ∨ R = 2) ∧ 4 ≤ z ∧ shortcutSlope j.val A * 3 ^ E = 3 ^ F ∧
      1048576 * triplingPositiveSmallPhaseBase 1 (z - 1) < triplingClockFiftyFiveSixShallowPrice D

private theorem fiftyFiveSeed {D : ℕ} (hlo : 18 ≤ D) (hhi : D ≤ 25) :
    ∃ A E : ℕ, fiftyFiveSixSuffixFits D A E ∧
      (shortcutRationalNumeratorStep ((3 : ℤ) ^ D))^[55] 1 = 3 ^ D * (A : ℤ) ∧
      shortcutRationalOddCount ((3 : ℤ) ^ D) 55 1 = D + E := by
  interval_cases D
  · exact ⟨1, 12, by unfold fiftyFiveSixSuffixFits; decide, by decide, by decide⟩
  · exact ⟨2, 12, by unfold fiftyFiveSixSuffixFits; decide, by decide, by decide⟩
  · exact ⟨1, 3, by unfold fiftyFiveSixSuffixFits; decide, by decide, by decide⟩
  · exact ⟨1, 3, by unfold fiftyFiveSixSuffixFits; decide, by decide, by decide⟩
  · exact ⟨2, 8, by unfold fiftyFiveSixSuffixFits; decide, by decide, by decide⟩
  · exact ⟨1, 4, by unfold fiftyFiveSixSuffixFits; decide, by decide, by decide⟩
  · exact ⟨1, 4, by unfold fiftyFiveSixSuffixFits; decide, by decide, by decide⟩
  · exact ⟨1, 3, by unfold fiftyFiveSixSuffixFits; decide, by decide, by decide⟩

/-- An exact clock-55 reference also supplies the clock-56 landing by one
step of the positive reference cycle. -/
theorem triplingClockFiftyFiveSixShallowLanding {D g u v : ℕ}
    (hDlo : 18 ≤ D) (hDhi : D ≤ 25) (hglo : 55 ≤ g) (hghi : g ≤ 56)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) :
    ∃ R E : ℕ, (R = 1 ∨ R = 2) ∧ 4 ≤ triplingPositiveLandingPhaseIndex R E ∧
      1048576 * triplingPositiveSmallPhaseBase 1 (triplingPositiveLandingPhaseIndex R E - 1) <
        triplingClockFiftyFiveSixShallowPrice D ∧
      shortcutStep^[g] u = R + 3 ^ E * v := by
  obtain ⟨A, E, hseed, hlanding, hodds⟩ := fiftyFiveSeed hDlo hDhi
  let j := g - 55
  have hj : j < 2 := by dsimp [j]; omega
  have hgj : g = 55 + j := by dsimp [j]; omega
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (55 + 0 : ℕ) * ((2 ^ j * v : ℕ) : ℤ) := by
    have h : (3 : ℕ) ^ D * u = 1 + 2 ^ (55 + 0 : ℕ) * (2 ^ j * v) := by
      rw [hshape, hgj, pow_add]
      ring
    exact_mod_cast h
  have hbase := triplingRationalReplay_scaled (m := D) (k := 0) (g := 55) (E := E) (A := A)
    (by omega) hx (by simpa only [Nat.sub_zero] using hlanding)
    (by simpa only [Nat.sub_zero] using hodds)
  rw [pow_zero, one_mul] at hbase
  obtain ⟨hR, hindex, hslope, hcap⟩ := hseed ⟨j, hj⟩
  refine ⟨shortcutStep^[j] A, fiftyFiveSixExponent j A E, hR, hindex, hcap, ?_⟩
  rw [show g = j + 55 by omega, iterate_add_apply, hbase,
    show A + 3 ^ E * (2 ^ j * v) = A + 2 ^ j * (3 ^ E * v) by ring,
    shortcutIterate_add_pow, ← mul_assoc, hslope]

private theorem fiftyFiveSixShallowPrice {d D g u v : ℕ} (hDlo : 18 ≤ D) (hDhi : D ≤ 25)
    (hglo : 55 ≤ g) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) :
    triplingClockFiftyFiveSixShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed : 3 ^ D * triplingClockFiftyFiveSixShallowPrice D ≤ 2 ^ (D + 52) := by
    interval_cases D <;> decide
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D + 52 ≤ d + g))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + g) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem fiftyFiveSixShallowLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {clock x y : ℕ} (h : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Positive shallow returns at both clocks, including the two earlier
shallow phases with larger ternary exponents. -/
theorem triplingAgreement_of_clockFiftyFiveSixShallowBand {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D g u v : ℕ} (hDlo : 18 ≤ D) (hDhi : D ≤ 25) (hglo : 55 ≤ g) (hghi : g ≤ 56)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hv : Odd v) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ g * v by positivity)) hshape
  have hmod : (1 + 2 ^ g * v) % 3 = 0 := by
    rw [← hshape]
    exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 3 (by omega : 1 ≤ D)).trans (dvd_mul_right _ _))
  have hunit : v % 3 ≠ 0 := by
    intro hv0
    have hmul : (2 ^ g * v) % 3 = 0 := by rw [Nat.mul_mod, hv0, mul_zero, Nat.zero_mod]
    rw [Nat.add_mod, hmul] at hmod
    exact (by decide : ((1 : ℕ) % 3 + 0) % 3 ≠ 0) hmod
  obtain ⟨R, E, hR, hindex, hcoefficient, hlanding⟩ :=
    triplingClockFiftyFiveSixShallowLanding hDlo hDhi hglo hghi hshape
  have hmin : 2 ^ 33 ≤ triplingClockFiftyFiveSixShallowPrice D := by
    unfold triplingClockFiftyFiveSixShallowPrice
    split_ifs <;> decide
  have hlow := (fiftyFiveSixShallowLabel hp (shortcutFork_halvings d u)).trans
    (fiftyFiveSixShallowLabel hp hlanding)
  have hhigh := triplingUpperHalving_upperLabel hp hu (by omega) hphase hshape
  have hcore := triplingAgreement_of_pricedPositiveLanding hp hW hv hunit hR hindex hmin hcoefficient
    (fiftyFiveSixShallowPrice hDlo hDhi hglo hphase hshape) hbelow
  exact hlow.trans (hcore.symm.trans hhigh.symm)

#print axioms triplingAgreement_of_pricedPositiveLanding
#print axioms triplingClockFiftyFiveSixShallowLanding
#print axioms triplingAgreement_of_clockFiftyFiveSixShallowBand

end CollatzConjecture
