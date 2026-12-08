import Collatz.Ledger.TriplingClockFiftyTwoShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 15000
set_option maxHeartbeats 450000

/-- The full-cap window reaches pure phase thirteen at its last flattened
edge. The higher protected comparisons use their smaller numerical prices. -/
def triplingPositiveProtectedEntryPrice (j : ℕ) : ℕ :=
  max (2 ^ 33)
    (max (1048576 * triplingPositiveSmallPhaseBase 1 25 + 1) (triplingPositiveMixedProxy j 1 + 1))

theorem triplingAgreement_of_protectedPositiveEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v j e : ℕ} (hv : Odd v) (hunit : v % 3 ≠ 0) (hj : 13 ≤ j) (he : e ≤ 1)
    (hraw : triplingPositiveProtectedEntryPrice j * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v j e) := by
  have hmin : 2 ^ 33 ≤ triplingPositiveProtectedEntryPrice j := le_max_left _ _
  have hsmall : 1048576 * triplingPositiveSmallPhaseBase 1 25 <
      triplingPositiveProtectedEntryPrice j :=
    (Nat.lt_succ_self _).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hproxy : triplingPositiveMixedProxy j 1 < triplingPositiveProtectedEntryPrice j :=
    (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hsmallBase : triplingPositiveSmallPhaseBase v 25 ≤
      triplingPositiveSmallPhaseBase 1 25 * v := by
    unfold triplingPositiveSmallPhaseBase
    rw [mul_one, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add hv.pos le_rfl
  have hsmallCost : 1048576 * triplingPositiveSmallPhaseBase v 25 < W b := calc
    _ ≤ (1048576 * triplingPositiveSmallPhaseBase 1 25) * v := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hsmallBase
    _ < triplingPositiveProtectedEntryPrice j * v := Nat.mul_lt_mul_of_pos_right hsmall hv.pos
    _ ≤ b := hraw
    _ ≤ W b := (extendedTriplingWeight_ge _).trans (hW.1 _)
  have hproxyBase : triplingPositiveMixedProxy j v ≤ triplingPositiveMixedProxy j 1 * v := by
    unfold triplingPositiveMixedProxy
    rw [mul_one, add_mul, mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  have hproxyCost : triplingPositiveMixedProxy j v < b :=
    (hproxyBase.trans_lt (Nat.mul_lt_mul_of_pos_right hproxy hv.pos)).trans_le hraw
  have hentry := triplingPositive_smallPhaseCapWindow hp hW.2.1 hv (a := 4) (z := 26)
    (by decide) (by decide) hsmallCost hbelow
  change P (9 * v) ↔ P (triplingMixedPhaseLabel v 13 0) at hentry
  have htail := triplingPositive_protectedPhaseWindow hp hW (i := 13) (j := j) (e := 0)
    (f := e) (by decide) hj (by decide) he hv (by rwa [max_eq_right hj]) hbelow
  have hnine := triplingOddNine_of_unitWithBudget hp hW hv hunit
    ((Nat.mul_le_mul_right v hmin).trans hraw) hbelow
  exact hnine.symm.trans (hentry.trans htail)

private def clock51LowThreeFamily : TriplingAffineCofactorFamily :=
  ⟨1458, 883, 2 ^ 33, 3, 0, 9, 0⟩

private def clock51LowFourFamily : TriplingAffineCofactorFamily :=
  ⟨1458, 883, 2 ^ 33, 9, 4, 9, 0⟩

private theorem clock51LowThreeChecked :
    (⟨0, 0, [⟨56514, 7, 0, 1, false, 1, 7, true⟩], (7, 1)⟩ :
      TriplingAffineCofactorChart).checked clock51LowThreeFamily = true := by decide

private theorem clock51LowFourChecked :
    (⟨0, 0, [⟨226071, 9, 0, 4, false, 1, 9, true⟩,
        ⟨56514, 7, 0, 1, false, 9, 7, true⟩], (7, 1)⟩ :
      TriplingAffineCofactorChart).checked clock51LowFourFamily = true := by decide

/-- Both low positive landings use the same final paid comparison. -/
theorem triplingClock51_lowPositivePhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v R : ℕ} (hres : v % 1458 = 883) (hphase : R = 1 ∨ R = 4)
    (hraw : 2 ^ 33 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (R + 9 * v) := by
  have ho : Odd v := Nat.odd_iff.mpr (by rw [← Nat.mod_mod_of_dvd v (by decide : 2 ∣ 1458), hres])
  have hunit : v % 3 ≠ 0 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 1458), hres]
    decide
  have hnine := triplingOddNine_of_unitWithBudget hp hW ho hunit hraw hbelow
  rcases hphase with rfl | rfl
  · have hentry : P (3 * v) ↔ P (9 * v) := by
      simpa only [clock51LowThreeFamily, add_zero] using triplingAgreement_of_affineCofactorChart hp hW
        clock51LowThreeChecked hres (Nat.mod_one _).symm hraw hbelow
    have hphase := triplingRationalBridgePhase hp (n := 0) (E := 2) (i := 1) ho (by decide)
    have hland : P (1 + 9 * v) ↔ P (3 * v) := by
      simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true, pow_one,
        show (3 : ℕ) ^ 2 = 9 by decide] using hphase
    exact hnine.symm.trans (hentry.symm.trans hland.symm)
  · have hentry : P (9 * v + 4) ↔ P (9 * v) := by
      simpa only [clock51LowFourFamily, add_zero] using triplingAgreement_of_affineCofactorChart hp hW
        clock51LowFourChecked hres (Nat.mod_one _).symm hraw hbelow
    simpa only [Nat.add_comm] using hnine.symm.trans hentry.symm

def triplingClockFiftyOneShallowOffset (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 4 else 1 + (51 - triplingUpperHalvingClock D) % 2

def triplingClockFiftyOneShallowExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 2 else
    triplingUpperHalvingExcess D + (51 - triplingUpperHalvingClock D + 1) / 2

private def fiftyOneShallowIndex (D : ℕ) : ℕ :=
  triplingPositiveLandingPhaseIndex (triplingClockFiftyOneShallowOffset D)
    (triplingClockFiftyOneShallowExponent D)

/-- Phase ten uses the protected splice. Every other paid phase uses its
exact final-edge price with the common OddNine allowance. -/
def triplingClockFiftyOneShallowPrice (D : ℕ) : ℕ :=
  if D = 10 then triplingPositiveProtectedEntryPrice 15 else
    max (2 ^ 33) (1048576 * triplingPositiveSmallPhaseBase 1 (fiftyOneShallowIndex D - 1) + 1)

private theorem fiftyOneReferenceClocks : ∀ D : Fin 26, 10 ≤ D.val → D.val ≠ 20 → D.val ≠ 21 →
    triplingUpperHalvingClock D.val ≤ 51 := by decide

theorem triplingClockFiftyOneShallowLanding {D u v : ℕ} (hmin : 10 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 51 * v) :
    shortcutStep^[51] u = triplingClockFiftyOneShallowOffset D +
      3 ^ triplingClockFiftyOneShallowExponent D * v := by
  by_cases hspecial : D = 20 ∨ D = 21
  · have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (51 + 0 : ℕ) * (v : ℤ) := by
      exact_mod_cast hshape
    have hcert : TriplingScaledClockReplay D 51 0 2 4 1 := by
      rcases hspecial with rfl | rfl <;> decide
    have h := triplingRationalReplay_scaled (m := D) (k := 0) (E := 2) (A := 4)
      (by omega) hx hcert.1 hcert.2
    simpa only [pow_zero, one_mul, triplingClockFiftyOneShallowOffset,
      triplingClockFiftyOneShallowExponent, ite_eq_left hspecial] using h
  · obtain ⟨profile⟩ := triplingUpperHalving_landing (by omega : 2 ≤ D) (by omega : D ≤ 42)
    have hclock := fiftyOneReferenceClocks ⟨D, by omega⟩ hmin
      (fun h => hspecial (Or.inl h)) (fun h => hspecial (Or.inr h))
    simpa only [triplingClockFiftyOneShallowOffset, triplingClockFiftyOneShallowExponent,
      ite_eq_right hspecial] using triplingUpperHalving_lift_afterPositive profile hclock hshape

private theorem fiftyOneShallowBudgetCheck : ∀ D : Fin 26, 10 ≤ D.val →
    3 ^ D.val * triplingClockFiftyOneShallowPrice D.val ≤ 2 ^ (D.val + 48) := by decide

private theorem fiftyOneShallowPrice {d D u v : ℕ} (hmin : 10 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 51 * v) :
    triplingClockFiftyOneShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := fiftyOneShallowBudgetCheck ⟨D, by omega⟩ hmin
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D + 48 ≤ d + 51))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 51) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem fiftyOneShallowPhases : ∀ D : Fin 26, 10 ≤ D.val →
    ((triplingClockFiftyOneShallowOffset D.val = 1 ∨ triplingClockFiftyOneShallowOffset D.val = 2) ∧
      4 ≤ fiftyOneShallowIndex D.val) ∨
    ((triplingClockFiftyOneShallowOffset D.val = 1 ∨ triplingClockFiftyOneShallowOffset D.val = 4) ∧
      triplingClockFiftyOneShallowExponent D.val = 2) ∨
    (triplingClockFiftyOneShallowOffset D.val = 1 ∧ triplingClockFiftyOneShallowExponent D.val = 1) := by
  decide

private theorem fiftyOneShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {D b v : ℕ} (hDlo : 10 ≤ D) (hDhi : D ≤ 25) (hv : Odd v) (hres : v % 1458 = 883)
    (hbudget : triplingClockFiftyOneShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingClockFiftyOneShallowOffset D + 3 ^ triplingClockFiftyOneShallowExponent D * v) := by
  have hunit : v % 3 ≠ 0 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 1458), hres]
    decide
  by_cases h10 : D = 10
  · subst D
    have h := triplingAgreement_of_protectedPositiveEntry hp hW hv hunit (j := 15) (e := 0)
      (by decide) (by decide) hbudget hbelow
    have hlanding := triplingRationalBridgePhase hp (n := 0) (E := 16) (i := 15) hv (by decide)
    have hl : P (1 + 3 ^ 16 * v) ↔ P (triplingMixedPhaseLabel v 15 0) := by
      simpa only [pow_zero, one_mul, Nat.zero_mod] using hlanding
    exact h.trans hl.symm
  · have hprice : max (2 ^ 33) (1048576 * triplingPositiveSmallPhaseBase 1
        (fiftyOneShallowIndex D - 1) + 1) * v ≤ b := by
      simpa only [triplingClockFiftyOneShallowPrice, ite_eq_right h10] using hbudget
    have hmin : 2 ^ 33 * v ≤ b := (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hprice
    rcases fiftyOneShallowPhases ⟨D, by omega⟩ hDlo with
      ⟨hR, hindex⟩ | ⟨hR, hE⟩ | ⟨hR, hE⟩
    · exact triplingAgreement_of_pricedPositiveLanding hp hW hv hunit hR hindex
        (le_max_left _ _) ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) hprice hbelow
    · change triplingClockFiftyOneShallowExponent D = 2 at hE
      rw [hE, show (3 : ℕ) ^ 2 = 9 by decide]
      exact triplingClock51_lowPositivePhase hp hW hres hR hmin hbelow
    · change triplingClockFiftyOneShallowOffset D = 1 at hR
      change triplingClockFiftyOneShallowExponent D = 1 at hE
      rw [hR, hE]
      have hl := triplingRationalBridgePhase hp (n := 0) (E := 1) (i := 0) hv (by decide)
      simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using hl.symm

private theorem fiftyOneShallowLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {clock x y : ℕ} (h : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem triplingAgreement_of_clockFiftyOneShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 10 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 51 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 51 * v by positivity)) hshape
  have hres : v % 1458 = 883 :=
    triplingUpperCofactorResidue (m := 6) (r := 883) (by omega) (by decide) hshape hv (by decide)
  have hland := triplingClockFiftyOneShallowLanding hDlo hDhi hshape
  have hlow := (fiftyOneShallowLabel hp (shortcutFork_halvings d u)).trans
    (fiftyOneShallowLabel hp hland)
  have hhigh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 51) hphase hshape
  have hcore := fiftyOneShallowComparison hp hW hDlo hDhi hv hres
    (fiftyOneShallowPrice hDlo hDhi hphase hshape) hbelow
  exact hlow.trans (hcore.symm.trans hhigh.symm)

private theorem fiftyOneEarlierCutoffs : ∀ D : Fin 10, ∀ phase : Bool, 5 ≤ D.val →
    triplingUpperEvenHelperThreshold (D.val - 3 + phase.toNat) D.val ≤ 51 := by decide

theorem triplingClockFiftyOneShallowPhaseLo_of_short {d D : ℕ}
    (hD5 : 5 ≤ D) (hphase : D = d + 2 ∨ D = d + 3)
    (hshort : 51 < triplingUpperEvenHelperThreshold d D) : 10 ≤ D := by
  by_contra! h
  rcases hphase with hphase | hphase
  · have hd : D - 3 + true.toNat = d := by simp; omega
    have hb := fiftyOneEarlierCutoffs ⟨D, h⟩ true hD5
    change triplingUpperEvenHelperThreshold (D - 3 + true.toNat) D ≤ 51 at hb
    rw [hd] at hb
    exact (not_lt_of_ge hb) hshort
  · have hd : D - 3 + false.toNat = d := by simp; omega
    have hb := fiftyOneEarlierCutoffs ⟨D, h⟩ false hD5
    change triplingUpperEvenHelperThreshold (D - 3 + false.toNat) D ≤ 51 at hb
    rw [hd] at hb
    exact (not_lt_of_ge hb) hshort

#print axioms triplingAgreement_of_protectedPositiveEntry
#print axioms triplingClock51_lowPositivePhase
#print axioms triplingClockFiftyOneShallowLanding
#print axioms triplingAgreement_of_clockFiftyOneShallow
#print axioms triplingClockFiftyOneShallowPhaseLo_of_short

end CollatzConjecture
