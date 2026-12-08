import Collatz.Ledger.TriplingClockFortyNineShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 15000
set_option maxHeartbeats 450000

private def clock47MixedNineFamily : TriplingAffineCofactorFamily :=
  ⟨486, 277, 7 * 2 ^ 33, 3 ^ 9, 0, 3 ^ 11, 2⟩

private def clock47LowFamily (m r a A : ℕ) : TriplingAffineCofactorFamily :=
  ⟨m, r, 2 ^ 29, 1, 0, a, A⟩

private theorem clock47MixedNineChecked :
    (⟨0, 0, [⟨551411731, 14, 4, 0, true, 1, 14, false⟩], (14, 1)⟩ :
      TriplingAffineCofactorChart).checked clock47MixedNineFamily = true := by decide

private theorem clock47NineChecked :
    (⟨0, 0, [⟨3403782, 13, 0, 4, true, 1, 13, true⟩], (13, 1)⟩ :
      TriplingAffineCofactorChart).checked (clock47LowFamily 486 277 9 0) = true := by decide

private theorem clock47EightyOnePlusTwoChecked :
    (⟨0, 0, [⟨3403782, 13, 0, 4, true, 1, 13, true⟩,
        ⟨9973, 3, 1, 0, false, 13, 3, true⟩], (3, 1)⟩ :
      TriplingAffineCofactorChart).checked (clock47LowFamily 486 277 81 2) = true := by decide

private theorem clock47PlusOneChecked :
    (⟨0, 0, [⟨425817, 10, 0, 4, true, 1, 10, true⟩,
        ⟨53244, 7, 0, 3, true, 10, 7, true⟩], (7, 1)⟩ :
      TriplingAffineCofactorChart).checked (clock47LowFamily 486 277 1 1) = true := by decide

private theorem clock47PlusFourChecked :
    (⟨0, 0, [⟨49356, 9, 0, 3, true, 1, 9, true⟩,
        ⟨791046, 13, 0, 4, true, 9, 13, true⟩], (13, 1)⟩ :
      TriplingAffineCofactorChart).checked (clock47LowFamily 13122 1735 1 4) = true := by decide

private theorem clock47LowSixthChecked :
    earlySignedCheck ⟨2 ^ 29 * 1735, 2 ^ 29 * 13122⟩ ⟨290, 2187⟩
      0 (9, 0) ⟨1735, 13122⟩ [⟨49356, 9, 0, 3, true, 1, 9, true⟩] = true := by decide

/-- A light helper reaches the mixed ninth phase within the phase-14 budget. -/
theorem triplingClock47_mixedNine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 486 = 277) (hraw : (7 * 2 ^ 33) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 9 * v) ↔ P (2 + 3 ^ 11 * v) := by
  simpa only [clock47MixedNineFamily, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock47MixedNineChecked
      hres (Nat.mod_one _).symm hraw hbelow

private theorem clock47PureLanding {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {E v : ℕ} (hE : 1 ≤ E) (hv : Odd v) : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
  have h := triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)
  simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using h

private theorem clock47PhaseFourteen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hunit : v % 3 ≠ 0) (hres : v % 486 = 277)
    (hbudget : (7 * 2 ^ 33) * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 3 ^ 11 * v) := by
  have hentry := triplingAgreement_of_pricedPositiveLanding hp hW (R := 1) (E := 10)
    hv hunit (Or.inl rfl) (by decide) (by decide) (by decide) hbudget hbelow
  exact hentry.trans ((clock47PureLanding hp (E := 10) (by decide) hv).trans
    (triplingClock47_mixedNine hp hW hres hbudget hbelow))

/-- With a cofactor-specific ninefold comparison the mixed sixth phase
needs only the last full-cap price of its own positive window. -/
theorem triplingClock47_mixedSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hres : v % 486 = 277) (hbudget : 2 ^ 32 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 3 ^ 8 * v) := by
  have hraw : 2 ^ 29 * v ≤ b :=
    (Nat.mul_le_mul_right v (by decide : (2 : ℕ) ^ 29 ≤ 2 ^ 32)).trans hbudget
  have hnine : P v ↔ P (9 * v) := by
    simpa only [clock47LowFamily, one_mul, add_zero] using
      triplingAgreement_of_affineCofactorChart hp hW clock47NineChecked
        hres (Nat.mod_one _).symm hraw hbelow
  have hbase : 1 + 2916 * v ≤ 2917 * v := by have := hv.pos; omega
  have hcap : 1048576 * triplingPositiveSmallPhaseBase v (13 - 1) < W b := calc
    _ = 1048576 * (1 + 2916 * v) := by norm_num [triplingPositiveSmallPhaseBase]; ring
    _ ≤ (1048576 * 2917) * v := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hbase
    _ < 2 ^ 32 * v := Nat.mul_lt_mul_of_pos_right (by decide) hv.pos
    _ ≤ b := hbudget
    _ ≤ W b := (extendedTriplingWeight_ge _).trans (hW.1 _)
  have hwindow := triplingPositive_smallPhaseCapWindow hp hW.2.1 hv (a := 4) (z := 13)
    (by decide) (by decide) hcap hbelow
  change P (9 * v) ↔ P (2 + 3 ^ 8 * v) at hwindow
  exact hnine.trans hwindow

private theorem clock47LowSixth {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 13122 = 1735) (hraw : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P ((5 + v) / 3) := by
  let j := v / 13122
  have hv : v = 1735 + 13122 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hy : (5 + v) / 3 = 2 * (290 + 2187 * j) := by rw [hv]; omega
  have hprice : (⟨2 ^ 29 * 1735, 2 ^ 29 * 13122⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 29 * 1735 + (2 ^ 29 * 13122) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcmp := earlySignedCheck_sound hp hW clock47LowSixthChecked j hprice hbelow
  change P (1735 + 13122 * j) ↔ P (290 + 2187 * j) at hcmp
  have hstep : shortcutStep ((5 + v) / 3) = 290 + 2187 * j := by
    rw [hy]
    simpa only [iterate_one, pow_one] using shortcutFork_halvings 1 (290 + 2187 * j)
  rw [← hv] at hcmp
  exact hcmp.trans (((hp _).trans (Iff.of_eq (congrArg P hstep))).symm)

def triplingClockFortySevenShallowOffset (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 5 else
    if D = 25 then 4 else 1 + (47 - triplingUpperHalvingClock D) % 2

def triplingClockFortySevenShallowExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 25 then 0 else
    triplingUpperHalvingExcess D + (47 - triplingUpperHalvingClock D + 1) / 2

def triplingClockFortySevenShallowDivisor (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 3 else 1

private def fortySevenShallowIndex (D : ℕ) : ℕ :=
  triplingPositiveLandingPhaseIndex (triplingClockFortySevenShallowOffset D)
    (triplingClockFortySevenShallowExponent D)

def triplingClockFortySevenShallowPrice (D : ℕ) : ℕ :=
  if 20 ≤ D then 2 ^ 29 else if D = 14 then 7 * 2 ^ 33 else if D = 19 then 2 ^ 32 else
    if D ≤ 10 then triplingPositiveLightEntryPrice (fortySevenShallowIndex D / 2) else
      max (2 ^ 33) (1048576 * triplingPositiveSmallPhaseBase 1 (fortySevenShallowIndex D - 1) + 1)

private theorem fortySevenReferenceClocks : ∀ D : Fin 26, 2 ≤ D.val →
    ¬ (D.val = 20 ∨ D.val = 21 ∨ D.val = 25) → triplingUpperHalvingClock D.val ≤ 47 := by decide

theorem triplingClockFortySevenShallowLanding {D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 47 * v) :
    shortcutStep^[47] u = (triplingClockFortySevenShallowOffset D +
      3 ^ triplingClockFortySevenShallowExponent D * v) / triplingClockFortySevenShallowDivisor D := by
  by_cases hspecial : D = 20 ∨ D = 21
  · have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (47 + 0 : ℕ) * (v : ℤ) := by
      exact_mod_cast hshape
    have hcert : TriplingScaledClockReplay D 47 1 0 5 1 := by
      rcases hspecial with rfl | rfl <;> decide
    have hl : 3 * shortcutStep^[47] u = 5 + v := by
      simpa only [pow_one, pow_zero, one_mul] using triplingRationalReplay_scaled
        (k := 1) (by omega) hx hcert.1 hcert.2
    have he : D = 20 ∨ D = 21 ∨ D = 25 := hspecial.elim Or.inl (fun h => Or.inr (Or.inl h))
    simp only [triplingClockFortySevenShallowOffset, triplingClockFortySevenShallowExponent,
      triplingClockFortySevenShallowDivisor, ite_eq_left hspecial, ite_eq_left he, pow_zero, one_mul]
    rw [← hl, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  by_cases h25 : D = 25
  · subst D
    have hx : (3 : ℤ) ^ 25 * (u : ℤ) = 1 + 2 ^ (47 + 0 : ℕ) * (v : ℤ) := by
      exact_mod_cast hshape
    change shortcutStep^[47] u = (4 + 3 ^ 0 * v) / 1
    simpa only [pow_zero, one_mul, Nat.div_one] using
      (triplingRationalReplay_scaled (m := 25) (k := 0) (E := 0) (A := 4)
        (by decide) hx (by decide) (by decide))
  · have hn : ¬ (D = 20 ∨ D = 21 ∨ D = 25) := by tauto
    obtain ⟨profile⟩ := triplingUpperHalving_landing hmin (by omega : D ≤ 42)
    have hclock := fortySevenReferenceClocks ⟨D, by omega⟩ hmin hn
    simpa only [triplingClockFortySevenShallowOffset, triplingClockFortySevenShallowExponent,
      triplingClockFortySevenShallowDivisor, ite_eq_right hspecial, ite_eq_right h25,
      ite_eq_right hn, Nat.div_one] using triplingUpperHalving_lift_afterPositive profile hclock hshape

private theorem fortySevenBudgetCheck : ∀ D : Fin 26, 2 ≤ D.val →
    3 ^ D.val * triplingClockFortySevenShallowPrice D.val ≤ 2 ^ (D.val - 3 + 47) := by decide

private theorem fortySevenShallowPrice {d D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 47 * v) :
    triplingClockFortySevenShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := fortySevenBudgetCheck ⟨D, by omega⟩ hmin
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 47 ≤ d + 47))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 47) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem fortySevenLateComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {D b v : ℕ} (hlo : 20 ≤ D) (hhi : D ≤ 25) (hres : v % 13122 = 1735)
    (hraw : 2 ^ 29 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((triplingClockFortySevenShallowOffset D + 3 ^ triplingClockFortySevenShallowExponent D * v) /
      triplingClockFortySevenShallowDivisor D) := by
  have hr : v % 486 = 277 := by rw [← Nat.mod_mod_of_dvd v (by decide : 486 ∣ 13122), hres]
  have hs := clock47LowSixth hp hW hres hraw hbelow
  have h81 : P v ↔ P (2 + 81 * v) := by
    simpa only [clock47LowFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock47EightyOnePlusTwoChecked
        hr (Nat.mod_one _).symm hraw hbelow
  have h1 : P v ↔ P (1 + v) := by
    simpa only [clock47LowFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock47PlusOneChecked
        hr (Nat.mod_one _).symm hraw hbelow
  have h4 : P v ↔ P (4 + v) := by
    simpa only [clock47LowFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock47PlusFourChecked
        hres (Nat.mod_one _).symm hraw hbelow
  interval_cases D <;> norm_num [triplingClockFortySevenShallowOffset,
    triplingClockFortySevenShallowExponent, triplingClockFortySevenShallowDivisor,
    triplingUpperHalvingClock, triplingUpperHalvingExcess]
  · exact hs
  · exact hs
  · exact h81
  · exact h1
  · exact h1
  · exact h4

private theorem fortySevenHighPhases : ∀ D : Fin 11, 2 ≤ D.val →
    triplingClockFortySevenShallowOffset D.val = 1 ∧
    13 ≤ triplingClockFortySevenShallowExponent D.val - 1 := by decide

private theorem fortySevenMiddlePhases : ∀ D : Fin 26,
    (11 ≤ D.val ∧ D.val < 20 ∧ D.val ≠ 14 ∧ D.val ≠ 19) →
    (triplingClockFortySevenShallowOffset D.val = 1 ∨ triplingClockFortySevenShallowOffset D.val = 2) ∧
      4 ≤ fortySevenShallowIndex D.val := by decide

private theorem fortySevenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hres : v % 9 = 7)
    (hwideRes : 20 ≤ D → v % 13122 = 1735)
    (hshortRes : 14 ≤ D → v % 486 = 277)
    (hbudget : triplingClockFortySevenShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((triplingClockFortySevenShallowOffset D + 3 ^ triplingClockFortySevenShallowExponent D * v) /
      triplingClockFortySevenShallowDivisor D) := by
  by_cases hlate : 20 ≤ D
  · have hprice : 2 ^ 29 * v ≤ b := by
      simpa only [triplingClockFortySevenShallowPrice, ite_eq_left hlate] using hbudget
    exact fortySevenLateComparison hp hW hlate hhi (hwideRes hlate) hprice hbelow
  have hnd : ¬ (D = 20 ∨ D = 21) := by omega
  simp only [triplingClockFortySevenShallowDivisor, ite_eq_right hnd, Nat.div_one]
  have hunit : v % 3 ≠ 0 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 9), hres]
    decide
  by_cases h14 : D = 14
  · have hr := hshortRes (by omega)
    subst D
    exact clock47PhaseFourteen hp hW hv hunit hr hbudget hbelow
  by_cases h19 : D = 19
  · have hr := hshortRes (by omega)
    subst D
    exact triplingClock47_mixedSix hp hW hv hr hbudget hbelow
  by_cases hhigh : D ≤ 10
  · obtain ⟨hR, hE⟩ := fortySevenHighPhases ⟨D, by omega⟩ hlo
    change triplingClockFortySevenShallowOffset D = 1 at hR
    change 13 ≤ triplingClockFortySevenShallowExponent D - 1 at hE
    let E := triplingClockFortySevenShallowExponent D
    have hi : fortySevenShallowIndex D / 2 = E - 1 := by
      simp only [fortySevenShallowIndex, triplingPositiveLandingPhaseIndex, hR, ite_true, E]
      omega
    have hprice : triplingPositiveLightEntryPrice (E - 1) * v ≤ b := by
      rw [← hi]
      simpa only [triplingClockFortySevenShallowPrice, ite_eq_right hlate, ite_eq_right h14,
        ite_eq_right h19, ite_eq_left hhigh] using hbudget
    have hentry := triplingAgreement_of_lightPositiveEntry_of_bridges hp hW hv hunit (by decide : 0 ≤ 1)
      (fun _ hlo hhi hc => triplingPositive_twoIndexBridge_of_modNine hp hW hlo hhi hv
        (by rw [hres]; decide) (by rw [hres]; decide) hc hbelow)
      (Or.inl hE) hprice hbelow
    rw [hR]
    exact hentry.trans (clock47PureLanding hp (E := E) (by omega) hv).symm
  have h11 : 11 ≤ D := by omega
  obtain ⟨hR, hindex⟩ := fortySevenMiddlePhases ⟨D, by omega⟩ ⟨h11, lt_of_not_ge hlate, h14, h19⟩
  have hprice : max (2 ^ 33) (1048576 * triplingPositiveSmallPhaseBase 1 (fortySevenShallowIndex D - 1) + 1) *
       v ≤ b := by
    simpa only [triplingClockFortySevenShallowPrice, ite_eq_right hlate, ite_eq_right h14,
      ite_eq_right h19, ite_eq_right hhigh] using hbudget
  exact triplingAgreement_of_pricedPositiveLanding hp hW hv hunit hR hindex
    (le_max_left _ _) ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) hprice hbelow

private theorem fortySevenShallowLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {clock x y : ℕ} (h : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem triplingAgreement_of_clockFortySevenShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 2 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 47 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 47 * v by positivity)) hshape
  have hr : v % 18 = 7 :=
    triplingUpperCofactorResidue (m := 2) (r := 7) hDlo (by decide) hshape hv (by decide)
  have hres : v % 9 = 7 := by rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 18), hr]
  have hwideRes (hlate : 20 ≤ D) : v % 13122 = 1735 :=
    triplingUpperCofactorResidue (m := 8) (r := 1735) (by omega) (by decide) hshape hv (by decide)
  have hshortRes (hle : 14 ≤ D) : v % 486 = 277 :=
    triplingUpperCofactorResidue (m := 5) (r := 277) (by omega) (by decide) hshape hv (by decide)
  have hland := triplingClockFortySevenShallowLanding hDlo hDhi hshape
  have hlow := (fortySevenShallowLabel hp (shortcutFork_halvings d u)).trans
    (fortySevenShallowLabel hp hland)
  have hhigh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 47) hphase hshape
  have hcore := fortySevenComparison hp hW hDlo hDhi hv hres hwideRes hshortRes
    (fortySevenShallowPrice hDlo hDhi hphase hshape) hbelow
  exact hlow.trans (hcore.symm.trans hhigh.symm)

#print axioms triplingClock47_mixedNine
#print axioms triplingClock47_mixedSix
#print axioms triplingClockFortySevenShallowLanding
#print axioms triplingAgreement_of_clockFortySevenShallow

end CollatzConjecture
