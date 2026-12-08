import Collatz.Ledger.TriplingClockFiftyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 15000
set_option maxHeartbeats 450000

private def clock48PhaseNineTenFamily : TriplingAffineCofactorFamily :=
  ⟨1458, 503, 3 * 2 ^ 35, 3 ^ 9, 0, 3 ^ 10, 0⟩

private theorem clock48PhaseNineTenChecked :
    (⟨0, 0, [⟨39602197, 3, 9, 0, false, 1, 3, true⟩,
        ⟨2002599955, 15, 5, 0, true, 3, 15, false⟩], (15, 1)⟩ :
      TriplingAffineCofactorChart).checked clock48PhaseNineTenFamily = true := by decide

/-- The affordable full-cap edge and a light comparison join pure phases
nine and ten throughout the forced residue. -/
theorem triplingClock48_phaseNineTen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 1458 = 503) (hraw : (3 * 2 ^ 35) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ 9 * v) ↔ P (3 ^ 10 * v) := by
  simpa only [clock48PhaseNineTenFamily, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock48PhaseNineTenChecked
      hres (Nat.mod_one _).symm hraw hbelow

private theorem clock48PhaseFourteen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hunit : v % 3 = 2) (hres : v % 1458 = 503)
    (hraw : (3 * 2 ^ 35) * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (1 + 3 ^ 11 * v) := by
  have hentry := triplingAgreement_of_pricedPositiveLanding hp hW (R := 1) (E := 10)
    hv (by rw [hunit]; decide) (Or.inl rfl) (by decide) (by decide) (by decide) hraw hbelow
  have h9' := triplingRationalBridgePhase hp (n := 0) (E := 10) (i := 9) hv (by decide)
  have h10' := triplingRationalBridgePhase hp (n := 0) (E := 11) (i := 10) hv (by decide)
  have h9 : P (1 + 3 ^ 10 * v) ↔ P (3 ^ 9 * v) := by
    simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using h9'
  have h10 : P (1 + 3 ^ 11 * v) ↔ P (3 ^ 10 * v) := by
    simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using h10'
  exact hentry.trans (h9.trans ((triplingClock48_phaseNineTen hp hW hres hraw hbelow).trans h10.symm))

private def clock48LowFamily (a A : ℕ) : TriplingAffineCofactorFamily :=
  ⟨13122, 10709, 2 ^ 29, 1, 0, a, A⟩

private def clock48LowTwentySevenFamily : TriplingAffineCofactorFamily :=
  ⟨1458, 503, 2 ^ 29, 1, 0, 27, 0⟩

private theorem clock48LowPlusThreeChecked :
    (⟨0, 0, [⟨9747540, 14, 0, 4, true, 1, 14, true⟩], (14, 1)⟩ :
      TriplingAffineCofactorChart).checked (clock48LowFamily 1 3) = true := by decide

private theorem clock48LowPlusTwoChecked :
    (⟨0, 0, [⟨9747540, 14, 0, 4, true, 1, 14, true⟩,
        ⟨9748998, 14, 0, 4, true, 14, 14, true⟩], (14, 1)⟩ :
      TriplingAffineCofactorChart).checked (clock48LowFamily 1 2) = true := by decide

private theorem clock48LowTriplePlusTwoChecked :
    (⟨0, 0, [⟨77980482, 17, 0, 4, true, 1, 17, true⟩,
        ⟨28558, 4, 1, 0, true, 17, 4, true⟩], (4, 1)⟩ :
      TriplingAffineCofactorChart).checked (clock48LowFamily 3 2) = true := by decide

private theorem clock48LowTwentySevenChecked :
    (⟨0, 0, [⟨4120578, 14, 0, 3, true, 1, 14, true⟩,
        ⟨36217, 4, 2, 0, false, 14, 4, true⟩], (4, 1)⟩ :
      TriplingAffineCofactorChart).checked clock48LowTwentySevenFamily = true := by decide

theorem triplingClock48_lowPositivePhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v R E : ℕ} (hv : Odd v) (hres : v % 13122 = 10709)
    (hphase : (R = 3 ∧ E = 0) ∨ (R = 1 ∧ E = 4) ∨ (R = 2 ∧ (E = 1 ∨ E = 0)))
    (hraw : 2 ^ 29 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (R + 3 ^ E * v) := by
  rcases hphase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · have h := triplingAgreement_of_affineCofactorChart hp hW clock48LowPlusThreeChecked
      hres (Nat.mod_one _).symm hraw hbelow
    simpa only [clock48LowFamily, pow_zero, one_mul, add_zero, Nat.add_comm] using h
  · have hsmall : v % 1458 = 503 := by
      rw [← Nat.mod_mod_of_dvd v (by decide : 1458 ∣ 13122), hres]
    have hentry : P v ↔ P (27 * v) := by
      simpa only [clock48LowTwentySevenFamily, one_mul, add_zero] using
        triplingAgreement_of_affineCofactorChart hp hW clock48LowTwentySevenChecked
          hsmall (Nat.mod_one _).symm hraw hbelow
    have hl := triplingRationalBridgePhase hp (n := 0) (E := 4) (i := 3) hv (by decide)
    have hf : P (1 + 3 ^ 4 * v) ↔ P (27 * v) := by
      simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true,
        show (3 : ℕ) ^ 3 = 27 by decide] using hl
    exact hentry.trans hf.symm
  · have h := triplingAgreement_of_affineCofactorChart hp hW clock48LowTriplePlusTwoChecked
      hres (Nat.mod_one _).symm hraw hbelow
    simpa only [clock48LowFamily, pow_one, one_mul, add_zero, Nat.add_comm] using h
  · have h := triplingAgreement_of_affineCofactorChart hp hW clock48LowPlusTwoChecked
      hres (Nat.mod_one _).symm hraw hbelow
    simpa only [clock48LowFamily, pow_zero, one_mul, add_zero, Nat.add_comm] using h

def triplingClockFortyEightShallowOffset (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 3 else
    if D = 25 then 2 else 1 + (48 - triplingUpperHalvingClock D) % 2

def triplingClockFortyEightShallowExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 25 then 0 else
    triplingUpperHalvingExcess D + (48 - triplingUpperHalvingClock D + 1) / 2

private def fortyEightShallowIndex (D : ℕ) : ℕ :=
  triplingPositiveLandingPhaseIndex (triplingClockFortyEightShallowOffset D)
    (triplingClockFortyEightShallowExponent D)

def triplingClockFortyEightShallowPrice (D : ℕ) : ℕ :=
  let z := fortyEightShallowIndex D
  if 20 ≤ D then 2 ^ 29 else
    if D = 14 then 3 * 2 ^ 35 else
      if 26 ≤ z then triplingPositiveLightEntryPrice (z / 2) else
        max (2 ^ 33) (1048576 * triplingPositiveSmallPhaseBase 1 (z - 1) + 1)

private theorem fortyEightReferenceClocks : ∀ D : Fin 26, 2 ≤ D.val →
    ¬ (D.val = 20 ∨ D.val = 21 ∨ D.val = 25) → triplingUpperHalvingClock D.val ≤ 48 := by decide

theorem triplingClockFortyEightShallowLanding {D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 48 * v) :
    shortcutStep^[48] u = triplingClockFortyEightShallowOffset D +
      3 ^ triplingClockFortyEightShallowExponent D * v := by
  by_cases hspecial : D = 20 ∨ D = 21 ∨ D = 25
  · have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (48 + 0 : ℕ) * (v : ℤ) := by
      exact_mod_cast hshape
    have hcert : TriplingScaledClockReplay D 48 0 (triplingClockFortyEightShallowExponent D)
        (triplingClockFortyEightShallowOffset D) 1 := by
      rcases hspecial with rfl | rfl | rfl <;> decide
    simpa only [pow_zero, one_mul] using
      (triplingRationalReplay_scaled (k := 0) (by omega) hx hcert.1 hcert.2)
  · obtain ⟨profile⟩ := triplingUpperHalving_landing hmin (by omega : D ≤ 42)
    have hclock := fortyEightReferenceClocks ⟨D, by omega⟩ hmin hspecial
    have hn1 : ¬ (D = 20 ∨ D = 21) := fun h => h.elim
      (fun he => hspecial (Or.inl he)) (fun he => hspecial (Or.inr (Or.inl he)))
    have hn2 : D ≠ 25 := fun h => hspecial (Or.inr (Or.inr h))
    simpa only [triplingClockFortyEightShallowOffset, triplingClockFortyEightShallowExponent,
      ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hspecial] using
      triplingUpperHalving_lift_afterPositive profile hclock hshape

private theorem fortyEightShallowBudgetCheck : ∀ D : Fin 26, 2 ≤ D.val →
    3 ^ D.val * triplingClockFortyEightShallowPrice D.val ≤ 2 ^ (D.val + 45) := by decide

private theorem fortyEightShallowPrice {d D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 48 * v) :
    triplingClockFortyEightShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := fortyEightShallowBudgetCheck ⟨D, by omega⟩ hmin
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D + 45 ≤ d + 48))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 48) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem fortyEightLatePhases : ∀ D : Fin 26, 20 ≤ D.val →
    let R := triplingClockFortyEightShallowOffset D.val
    let E := triplingClockFortyEightShallowExponent D.val
    (R = 3 ∧ E = 0) ∨ (R = 1 ∧ E = 4) ∨ (R = 2 ∧ (E = 1 ∨ E = 0)) := by decide

private theorem fortyEightEarlyPhases : ∀ D : Fin 26, 2 ≤ D.val → D.val < 20 →
    let R := triplingClockFortyEightShallowOffset D.val
    (R = 1 ∨ R = 2) ∧ 4 ≤ fortyEightShallowIndex D.val ∧
      (26 ≤ fortyEightShallowIndex D.val → R = 2) := by decide

private theorem fortyEightShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {D b v : ℕ} (hDlo : 2 ≤ D) (hDhi : D ≤ 25) (hv : Odd v) (hu : v % 3 = 2)
    (hlateRes : 20 ≤ D → v % 13122 = 10709) (hfourteenRes : D = 14 → v % 1458 = 503)
    (hbudget : triplingClockFortyEightShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingClockFortyEightShallowOffset D + 3 ^ triplingClockFortyEightShallowExponent D * v) := by
  by_cases hlate : 20 ≤ D
  · have hprice : 2 ^ 29 * v ≤ b := by
      simpa only [triplingClockFortyEightShallowPrice, ite_eq_left hlate] using hbudget
    exact triplingClock48_lowPositivePhase hp hW hv (hlateRes hlate)
      (fortyEightLatePhases ⟨D, by omega⟩ hlate) hprice hbelow
  by_cases h14 : D = 14
  · have hsmall := hfourteenRes h14
    subst D
    exact clock48PhaseFourteen hp hW hv hu hsmall hbudget hbelow
  obtain ⟨hR, hindex, hwide⟩ := fortyEightEarlyPhases ⟨D, by omega⟩ hDlo (lt_of_not_ge hlate)
  by_cases hl : 26 ≤ fortyEightShallowIndex D
  · have hprice : triplingPositiveLightEntryPrice (fortyEightShallowIndex D / 2) * v ≤ b := by
      simpa only [triplingClockFortyEightShallowPrice, ite_eq_right hlate, ite_eq_right h14,
        ite_eq_left hl] using hbudget
    have hj : 13 ≤ fortyEightShallowIndex D / 2 := by omega
    have he : fortyEightShallowIndex D % 2 ≤ 1 := by omega
    have hwide' : triplingClockFortyEightShallowOffset D = 2 := hwide hl
    let E := triplingClockFortyEightShallowExponent D
    have hs : fortyEightShallowIndex D = 2 * (E - 2) + 1 := by
      unfold fortyEightShallowIndex
      rw [hwide'] <;> rfl
    have hlabel := triplingAgreement_of_lightPositiveEntry hp hW hv hu he (Or.inl hj) hprice hbelow
    rw [hs, show (2 * (E - 2) + 1) / 2 = E - 2 by omega,
      show (2 * (E - 2) + 1) % 2 = 1 by omega] at hlabel
    change P v ↔ P (2 + 3 ^ (E - 2 + 2) * v) at hlabel
    have hge : 2 ≤ E := by rw [hs] at hl; omega
    rw [Nat.sub_add_cancel hge] at hlabel
    rwa [hwide']
  · have hprice : max (2 ^ 33) (1048576 * triplingPositiveSmallPhaseBase 1
        (fortyEightShallowIndex D - 1) + 1) * v ≤ b := by
      simpa only [triplingClockFortyEightShallowPrice, ite_eq_right hlate,
        ite_eq_right h14, ite_eq_right hl] using hbudget
    exact triplingAgreement_of_pricedPositiveLanding hp hW hv (by rw [hu]; decide)
      hR hindex (le_max_left _ _) ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) hprice hbelow

private theorem fortyEightShallowLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {clock x y : ℕ} (h : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem triplingAgreement_of_clockFortyEightShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 2 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 48 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 48 * v by positivity)) hshape
  have hland := triplingClockFortyEightShallowLanding hDlo hDhi hshape
  have hlow := (fortyEightShallowLabel hp (shortcutFork_halvings d u)).trans
    (fortyEightShallowLabel hp hland)
  have hhigh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 48) hphase hshape
  have hprice := fortyEightShallowPrice hDlo hDhi hphase hshape
  have hlateRes (hlate : 20 ≤ D) : v % 13122 = 10709 :=
    triplingUpperCofactorResidue (m := 8) (r := 10709) (by omega) (by decide) hshape hv (by decide)
  have hfourteenRes (h14 : D = 14) : v % 1458 = 503 :=
    triplingUpperCofactorResidue (m := 6) (r := 503) (by omega) (by decide) hshape hv (by decide)
  have hu' : v % 3 = 2 := by
    have hr : v % (2 * 3 ^ 1) = 5 :=
      triplingUpperCofactorResidue (m := 1) (r := 5) (by omega) (by decide) hshape hv (by decide)
    rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 2 * 3 ^ 1), hr]
  have hcore := fortyEightShallowComparison hp hW hDlo hDhi hv hu'
    hlateRes hfourteenRes hprice hbelow
  exact hlow.trans (hcore.symm.trans hhigh.symm)

#print axioms triplingClock48_phaseNineTen
#print axioms triplingClock48_lowPositivePhase
#print axioms triplingClockFortyEightShallowLanding
#print axioms triplingAgreement_of_clockFortyEightShallow

end CollatzConjecture
