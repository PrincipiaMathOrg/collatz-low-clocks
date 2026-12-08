import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingResonantPhaseThreeBlockedMixed

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1300000

private theorem phaseThreePowerFive_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a b : ℕ} (h : shortcutStep^[n] a = b) : P a ↔ P b := by
  subst b
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

def triplingPowerFiveHelper (w : ℕ) : ℕ := (8192 * w - 92) / 81

/-- Two ordinary steps retime the negative phase. The protected comparison
then moves to a lower visitor with price `171 * w + 19`. -/
theorem triplingPowerFiveReturn_landings {w : ℕ} (hw : w % 324 = 1) :
    let c := triplingPowerFiveHelper w
    shortcutStep^[2] (243 * w - 1) = (729 * w - 1) / 4 ∧
      shortcutStep^[15] (9 * c - 1) = (729 * w - 1) / 4 ∧
      shortcutStep^[14] c = (9 * w + 1) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, w = 1 + 324 * k := ⟨w / 324, by omega⟩
  dsimp only [triplingPowerFiveHelper]
  have hc : (8192 * (1 + 324 * k) - 92) / 81 = 100 + 32768 * k := by omega
  rw [hc]
  refine ⟨?_, ?_, ?_⟩
  · rw [show 243 * (1 + 324 * k) - 1 = 242 + 2 ^ 2 * (19683 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[2] 242 = 182 by decide,
      show shortcutSlope 2 242 = 3 by decide]
    omega
  · rw [show 9 * (100 + 32768 * k) - 1 = 899 + 2 ^ 15 * (9 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[15] 899 = 182 by decide,
      show shortcutSlope 15 899 = 6561 by decide]
    omega
  · rw [show 100 + 32768 * k = 100 + 2 ^ 14 * (2 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[14] 100 = 5 by decide,
      show shortcutSlope 14 100 = 729 by decide]
    omega

private theorem powerFiveHelper_admissible {w : ℕ} (hw : w % 2916 = 1) :
    0 < triplingPowerFiveHelper w ∧ triplingPowerFiveHelper w % 9 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, w = 1 + 2916 * k := ⟨w / 2916, by omega⟩
  dsimp only [triplingPowerFiveHelper]
  rw [show (8192 * (1 + 2916 * k) - 92) / 81 = 100 + 294912 * k by omega]
  omega

/-- Any parent with this pure negative phase can use the same paid return.
Only the exact comparison price and the lower visitor's interval are required. -/
theorem triplingAgreement_of_powerFiveIntervalReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hw : w % 2916 = 1) (hcost : 171 * w + 19 < W b)
    (hprice : W (triplingPowerFiveHelper w) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P w ↔ P (243 * w - 1) := by
  have hw324 : w % 324 = 1 := (Nat.mod_mod_of_dvd w (by decide : 324 ∣ 2916)).symm.trans
    (congrArg (fun n : ℕ => n % 324) hw)
  obtain ⟨hupper, hQ, hc⟩ := triplingPowerFiveReturn_landings hw324
  obtain ⟨hcpos, hc9⟩ := powerFiveHelper_admissible hw
  have hstep := hbelow _ hcpos hc9 hprice
  have hleft := TriplingInitialInterval38.initial_interval hp hW hbelow
    (show 0 < w by omega) (show 38 * w < W b by omega)
  have hright := TriplingInitialInterval38.initial_interval hp hW hbelow
    (show 0 < (9 * w + 1) / 2 by omega) (show 38 * ((9 * w + 1) / 2) < W b by omega)
  exact hleft.trans ((phaseThreePowerFive_label hp hupper).trans
    ((phaseThreePowerFive_label hp hQ).symm.trans
      (hstep.symm.trans ((phaseThreePowerFive_label hp hc).trans hright)))).symm

/-- Retiming four shortcuts on each arm works at every factor-three state
with this scaled base, irrespective of the clock producing the state. -/
theorem triplingAgreement_of_threeMinusOnePowerFive {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hw : w % 2916 = 1) (hcost : 171 * w + 19 < W b)
    (hprice : W (triplingPowerFiveHelper w) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (16 * w) ↔ P (3 * (16 * w) - 1) := by
  have hleft : shortcutStep^[4] (16 * w) = w := shortcutFork_halvings 4 w
  have hright := adaptive_odd_shift 4 (3 * w) (by omega : 0 < 3 * w)
  rw [show (2 : ℕ) ^ 4 * (3 * w) = 3 * (16 * w) by ring,
    show (3 : ℕ) ^ 4 * (3 * w) = 243 * w by ring] at hright
  exact (phaseThreePowerFive_label hp hleft).trans
    ((triplingAgreement_of_powerFiveIntervalReturn hp hW hw hcost hprice hbelow).trans
      (phaseThreePowerFive_label hp hright).symm)

def TriplingClockFourPhaseThreePowerFiveCovered (b : ℕ) : Prop := b % 2359296 = 262

/-- The complete depth-one phase-three progression with the first mixed
landing divisible by sixteen and normalized cofactor one modulo four. -/
theorem triplingAgreement_of_clockFourPhaseThreePowerFiveCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockFourPhaseThreePowerFiveCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 262 + 2359296 * k := ⟨b / 2359296, by
    change b % 2359296 = 262 at h; omega⟩
  let b := 262 + 2359296 * k
  let w := 1 + 8748 * k
  let q := 1 + 9216 * k
  let i := 576 * k
  change P b ↔ P (9 * b - 1)
  have hWb : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hlightA : W (19 + 288 * i) ≤ 19 + 288 * i := by
    have hcheck : TriplingAffineRoute.light (19, 165888) = true := by decide
    have hv : TriplingAffineRoute.value (19, 165888) k = 19 + 288 * i := by dsimp [i, TriplingAffineRoute.value]; ring
    simpa only [hv] using TriplingAffineRoute.light_sound hW hcheck k
  have hlightC : W (triplingPowerFiveHelper w) ≤ triplingPowerFiveHelper w := by
    have hcheck : TriplingAffineRoute.light (100, 884736) = true := by decide
    have hv : TriplingAffineRoute.value (100, 884736) k = triplingPowerFiveHelper w := by
      dsimp [w, TriplingAffineRoute.value, triplingPowerFiveHelper]; omega
    simpa only [hv] using TriplingAffineRoute.light_sound hW hcheck k
  have hpriceA : W (19 + 288 * i) < W b := hlightA.trans_lt
    ((show 19 + 288 * i < b by dsimp [i, b]; omega).trans_le hWb)
  have hpriceC : W (triplingPowerFiveHelper w) < W b := hlightC.trans_lt
    ((show triplingPowerFiveHelper w < b by dsimp [w, b, triplingPowerFiveHelper]; omega).trans_le hWb)
  have hw : w % 2916 = 1 := by dsimp [w]; omega
  have hcost : 171 * w + 19 < W b := (show 171 * w + 19 < b by dsimp [w, b]; omega).trans_le hWb
  have hY : 16 + 243 * i = 16 * w := by dsimp [i, w]; ring
  have hret := triplingAgreement_of_threeMinusOnePowerFive hp hW hw hcost hpriceC hbelow
  rw [← hY] at hret
  have hmix := (triplingAgreement_iff_blockedMixedLift hp hpriceA hbelow).mpr hret
  have hq : Odd q := Nat.odd_iff.mpr (by dsimp [q]; omega)
  have hx : triplingPhaseThreeEvenCoordinate 0 q = 14 + 216 * i := by
    dsimp [triplingPhaseThreeEvenCoordinate, q, i]
    omega
  have hb : 2 ^ 1 * (3 + 32 * (2 ^ (2 * 0 + 2) * q)) = b := by dsimp [b, q]; ring
  have houter := triplingAgreement_iff_phaseThreeEvenPrecision hp (d := 1) (L := 0) (Or.inr rfl) hq
  dsimp only at houter
  rw [hb, hx] at houter
  exact houter.mpr hmix

#print axioms triplingPowerFiveReturn_landings
#print axioms triplingAgreement_of_powerFiveIntervalReturn
#print axioms triplingAgreement_of_threeMinusOnePowerFive
#print axioms triplingAgreement_of_clockFourPhaseThreePowerFiveCovered

end CollatzConjecture
