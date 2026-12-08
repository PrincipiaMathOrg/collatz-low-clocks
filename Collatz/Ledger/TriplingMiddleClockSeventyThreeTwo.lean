import Collatz.Ledger.TriplingAffineCofactorCharts
import Collatz.Ledger.TriplingMiddleClockSeventyFour
import Collatz.Ledger.TriplingUpperEvenHelper

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/-- These are the middle phases with effective cutoff 74 after the clock-74 return. -/
def TriplingMiddleSeventyThreeCohort (D : ℕ) : Prop := D = 31 ∨ D = 32 ∨ 35 ≤ D

private theorem middleClock73EarlierThresholds : ∀ D : Fin 35, ∀ phase : Bool,
    5 ≤ D.val → D.val ≠ 31 → D.val ≠ 32 →
    triplingUpperEvenHelperThreshold (D.val - 3 + phase.toNat) D.val ≤ 71 := by decide

/-- Outside the two middle cohorts, the old phase threshold already
excludes both clocks 73 and 72. -/
theorem triplingUpperEvenHelperThreshold_le71_outsideMiddleSeventyThree {d D : ℕ}
    (hD : 5 ≤ D) (hphase : D = d + 2 ∨ D = d + 3)
    (hnot : ¬ TriplingMiddleSeventyThreeCohort D) : triplingUpperEvenHelperThreshold d D ≤ 71 := by
  have h34 : D < 35 := by unfold TriplingMiddleSeventyThreeCohort at hnot; omega
  have h31 : D ≠ 31 := fun h => hnot (Or.inl h)
  have h32 : D ≠ 32 := fun h => hnot (Or.inr (Or.inl h))
  rcases hphase with h | h
  · have hd : D - 3 + true.toNat = d := by simp; omega
    simpa only [hd] using middleClock73EarlierThresholds ⟨D, h34⟩ true hD h31 h32
  · have hd : D - 3 + false.toNat = d := by simp; omega
    simpa only [hd] using middleClock73EarlierThresholds ⟨D, h34⟩ false hD h31 h32

private def clock73MiddleHighFamily : TriplingAffineCofactorFamily := ⟨486, 13, 2 ^ 30, 9, 4, 1, 0⟩
private def clock73MiddleHighChart : TriplingAffineCofactorChart :=
  ⟨0, 0, [⟨653994, 15, 0, 4, false, 1, 15, true⟩, ⟨162648, 13, 0, 4, false, 15, 13, true⟩,
    ⟨325404, 14, 0, 3, true, 13, 14, true⟩], (14, 1)⟩

private def clock73MiddleLowFamily : TriplingAffineCofactorFamily := ⟨1458, 499, 2 ^ 29, 27, 2, 1, 0⟩
private def clock73MiddleLowChart : TriplingAffineCofactorChart :=
  ⟨0, 0, [⟨4088502, 14, 0, 3, true, 1, 14, true⟩, ⟨1022139, 12, 0, 4, true, 14, 12, true⟩], (12, 1)⟩

private def clock72MiddleHighFamily : TriplingAffineCofactorFamily := ⟨39366, 9017, 2 ^ 26, 9, 8, 1, 0⟩
private def clock72MiddleHighChart : TriplingAffineCofactorChart :=
  ⟨0, 0, [⟨683883, 12, 0, 4, false, 1, 12, true⟩, ⟨341956, 11, 0, 0, true, 12, 11, true⟩], (11, 1)⟩

private def clock72MiddleLowFamily : TriplingAffineCofactorFamily := ⟨39366, 9017, 2 ^ 28, 3, 0, 1, 0⟩
private def clock72MiddleLowChart : TriplingAffineCofactorChart :=
  ⟨0, 0, [⟨175093488, 20, 0, 4, false, 1, 20, true⟩, ⟨324613, 3, 5, 0, false, 20, 3, true⟩,
    ⟨175092759, 20, 0, 4, false, 3, 20, true⟩], (20, 1)⟩

/-- The clock-73 comparison at the trimmed positive reference. -/
theorem triplingMiddleClock73_highPhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 486 = 13) (hprice : 2 ^ 30 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (9 * v + 4) ↔ P v := by
  simpa [clock73MiddleHighFamily] using triplingAgreement_of_affineCofactorChart
    (f := clock73MiddleHighFamily) (r := clock73MiddleHighChart) hp hW
    (by decide) hres (by simp [clock73MiddleHighChart, Nat.mod_one]) hprice hbelow

/-- The clock-73 comparison immediately after the first positive odd step. -/
theorem triplingMiddleClock73_lowPhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 1458 = 499) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (27 * v + 2) ↔ P v := by
  simpa [clock73MiddleLowFamily] using triplingAgreement_of_affineCofactorChart
    (f := clock73MiddleLowFamily) (r := clock73MiddleLowChart) hp hW
    (by decide) hres (by simp [clock73MiddleLowChart, Nat.mod_one]) hprice hbelow

/-- The clock-72 comparison at the start of the common even suffix. -/
theorem triplingMiddleClock72_highPhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 39366 = 9017) (hprice : 2 ^ 26 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (9 * v + 8) ↔ P v := by
  simpa [clock72MiddleHighFamily] using triplingAgreement_of_affineCofactorChart
    (f := clock72MiddleHighFamily) (r := clock72MiddleHighChart) hp hW
    (by decide) hres (by simp [clock72MiddleHighChart, Nat.mod_one]) hprice hbelow

/-- The pure tripling comparison at the shorter positive reference. -/
theorem triplingMiddleClock72_lowPhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 39366 = 9017) (hprice : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 * v) ↔ P v := by
  simpa [clock72MiddleLowFamily] using triplingAgreement_of_affineCofactorChart
    (f := clock72MiddleLowFamily) (r := clock72MiddleLowChart) hp hW
    (by decide) hres (by simp [clock72MiddleLowChart, Nat.mod_one]) hprice hbelow

private theorem middleClock_oddResidue {g D m u v seed : ℕ} (hD : m ≤ D)
    (hv : Odd v) (hseedOdd : Odd seed) (hsmall : seed < 2 * 3 ^ m)
    (hseed : (1 + 2 ^ g * seed) % 3 ^ m = 0)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) : v % (2 * 3 ^ m) = seed := by
  have hdiv : 3 ^ m ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hmod : Nat.ModEq (3 ^ m) (1 + 2 ^ g * v) (1 + 2 ^ g * seed) := by
    change (1 + 2 ^ g * v) % 3 ^ m = (1 + 2 ^ g * seed) % 3 ^ m
    rw [← hshape, Nat.mod_eq_zero_of_dvd hdiv, hseed]
  have he := (Nat.ModEq.add_left_cancel' 1 hmod).cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left m).pow_right g)
  have hodd : Nat.ModEq 2 v seed := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hseedOdd).symm
  have h := (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 3).pow_right m)).mp ⟨hodd, he⟩
  change v % (2 * 3 ^ m) = seed % (2 * 3 ^ m) at h
  rwa [Nat.mod_eq_of_lt hsmall] at h

private theorem middleClockShorter_lift {D h u v : ℕ} (hD : D = 31 ∨ D = 32)
    (hshape : 3 ^ D * u = 1 + 2 ^ (72 + h) * v) :
    shortcutStep^[72] u = 1 + 2 ^ h * (9 * v) := by
  have ht : triplingUpperHalvingClock D = 72 := by rcases hD with rfl | rfl <;> decide
  have hE : triplingUpperHalvingExcess D = 2 := by rcases hD with rfl | rfl <;> decide
  have hprofile : Nonempty (TriplingUpperHalvingLanding D 72 2) := by
    simpa only [ht, hE] using triplingUpperHalving_landing (by omega : 2 ≤ D) (by omega : D ≤ 42)
  obtain ⟨profile⟩ := hprofile
  simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using triplingUpperHalving_lift profile hshape

private theorem middleClock73Two_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a z clock : ℕ} (h : shortcutStep^[clock] a = z) : P a ↔ P z := by
  subst z
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem middleClock73Two_join {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d D g u v x : ℕ} (hphase : D = d + 2 ∨ D = d + 3) (hg : 2 ≤ g)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hland : shortcutStep^[g] u = x)
    (hcore : P x ↔ P v) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hx
    rw [hx, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ g * v by positivity)) hshape
  have hleft := (middleClock73Two_label hp (shortcutFork_halvings d u)).trans (middleClock73Two_label hp hland)
  have hright := triplingUpperHalving_upperLabel hp hu hg hphase hshape
  exact hleft.trans (hcore.trans hright.symm)

/-- Both middle cohorts return at clock 73. -/
theorem triplingAgreement_of_middleClockSeventyThree {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hcohort : TriplingMiddleSeventyThreeCohort D) (hmax : D ≤ 40)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 73 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases hD : 35 ≤ D
  · have hland := (triplingMiddleHigh_lift_atClock (g := 73) (a := 4) hD hmax
      (by decide) (by decide) hshape).trans (Nat.add_comm 4 (9 * v))
    have hres : v % 486 = 13 := middleClock_oddResidue (m := 5) (by omega)
      hv (by decide) (by decide) (by decide) hshape
    have hprice := triplingUpperCofactor_price_of_powerBound (d := d) (C := 30) hshape (by omega)
    exact middleClock73Two_join hp hphase (by decide) hshape hland
      (triplingMiddleClock73_highPhase hp hW hres hprice hbelow)
  · have hD' : D = 31 ∨ D = 32 := by unfold TriplingMiddleSeventyThreeCohort at hcohort; omega
    have hprefix := middleClockShorter_lift (h := 1) hD' hshape
    have hstep : shortcutStep^[1] (1 + 2 ^ 1 * (9 * v)) = 27 * v + 2 := by
      rw [shortcutIterate_add_pow]
      change 2 + 3 * (9 * v) = _
      ring
    have hland : shortcutStep^[73] u = 27 * v + 2 := by
      change shortcutStep^[1 + 72] u = _
      rw [iterate_add_apply, hprefix, hstep]
    have hres : v % 1458 = 499 := middleClock_oddResidue (m := 6) (by omega)
      hv (by decide) (by decide) (by decide) hshape
    have hprice := triplingUpperCofactor_price_of_powerBound (d := d) (C := 29) hshape (by omega)
    exact middleClock73Two_join hp hphase (by decide) hshape hland
      (triplingMiddleClock73_lowPhase hp hW hres hprice hbelow)

/-- Both middle cohorts return at clock 72. -/
theorem triplingAgreement_of_middleClockSeventyTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hcohort : TriplingMiddleSeventyThreeCohort D) (hmax : D ≤ 40)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 72 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hD₉ : 9 ≤ D := by unfold TriplingMiddleSeventyThreeCohort at hcohort; omega
  have hres : v % 39366 = 9017 := middleClock_oddResidue (m := 9) hD₉
    hv (by decide) (by decide) (by decide) hshape
  by_cases hD : 35 ≤ D
  · have hland := (triplingMiddleHigh_lift_atClock (g := 72) (a := 8) hD hmax
      (by decide) (by decide) hshape).trans (Nat.add_comm 8 (9 * v))
    have hprice := triplingUpperCofactor_price_of_powerBound (d := d) (C := 26) hshape (by omega)
    exact middleClock73Two_join hp hphase (by decide) hshape hland
      (triplingMiddleClock72_highPhase hp hW hres hprice hbelow)
  · have hD' : D = 31 ∨ D = 32 := by unfold TriplingMiddleSeventyThreeCohort at hcohort; omega
    have hland : shortcutStep^[72] u = 1 + 9 * v := by
      simpa only [pow_zero, one_mul] using middleClockShorter_lift (h := 0) hD' hshape
    have hsib : shortcutStep (1 + 9 * v) = shortcutStep (3 * v) := by
      have he : Even (1 + 9 * v) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hv; omega)
      have ho : ¬ Even (3 * v) := Nat.not_even_iff_odd.mpr ((by decide : Odd 3).mul hv)
      simp only [shortcutStep, ite_eq_left he, ite_eq_right ho]
      omega
    have hparent := hp (1 + 9 * v)
    rw [hsib] at hparent
    have hprice := triplingUpperCofactor_price_of_powerBound (d := d) (C := 28) hshape (by omega)
    exact middleClock73Two_join hp hphase (by decide) hshape hland
      (hparent.trans ((hp (3 * v)).symm.trans (triplingMiddleClock72_lowPhase hp hW hres hprice hbelow)))

#print axioms triplingUpperEvenHelperThreshold_le71_outsideMiddleSeventyThree
#print axioms triplingMiddleClock73_highPhase
#print axioms triplingMiddleClock73_lowPhase
#print axioms triplingMiddleClock72_highPhase
#print axioms triplingMiddleClock72_lowPhase
#print axioms triplingAgreement_of_middleClockSeventyThree
#print axioms triplingAgreement_of_middleClockSeventyTwo

end CollatzConjecture
