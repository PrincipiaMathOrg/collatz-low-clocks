import Collatz.Ledger.TriplingClockFiftyOneShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 15000
set_option maxHeartbeats 450000

/-- The first three light two-index bases avoid both ternary charges
when the cofactor is two modulo three. -/
theorem triplingPositive_twoIndexBridge_of_unitTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b i v : ℕ} (hlo : 10 ≤ i) (hhi : i ≤ 12) (hv : Odd v) (hunit : v % 3 = 2)
    (hcost : triplingPositiveTwoIndexBase i v < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ i * v) ↔ P (3 ^ (i + 2) * v) := by
  let q := (3 : ℕ) ^ (i - 8)
  let k := (2 ^ 21 * v) / 3
  have hmod : (2 ^ 21 * v) % 3 = 1 := by rw [Nat.mul_mod, hunit] <;> decide
  have hs : 2 ^ 21 * v = 1 + 3 * k := by
    rw [← hmod]
    exact (Nat.mod_add_div _ _).symm
  have hshape : triplingPositiveTwoIndexBase i v = 10 + q + (3 * q) * k := calc
    _ = 10 + q * (2 ^ 21 * v) := by unfold triplingPositiveTwoIndexBase; dsimp only [q]; ring
    _ = _ := by rw [hs]; ring
  have hq : 9 ≤ q :=
    Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : 2 ≤ i - 8)
  have hres : triplingPositiveTwoIndexBase i v % (3 * q) = 10 + q := by
    rw [hshape, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 10 + q < 3 * q)]
  have hd : 3 * q ∣ 4782969 := by dsimp only [q]; interval_cases i <;> decide
  have hnot1 : 10 + q ≠ 1 % (3 * q) := by dsimp only [q]; interval_cases i <;> decide
  have hnot17 : 10 + q ≠ 4782952 % (3 * q) := by dsimp only [q]; interval_cases i <;> decide
  have hav (r : ℕ) (hr : 10 + q ≠ r % (3 * q)) :
      triplingPositiveTwoIndexBase i v % 4782969 ≠ r := by
    intro he
    apply hr
    rw [← hres, ← Nat.mod_mod_of_dvd (triplingPositiveTwoIndexBase i v) hd, he]
  exact triplingPositive_twoIndexBridge hp hW hlo hv hcost
    (hav _ hnot1) (hav _ hnot17) hbelow

/-- Enter the protected window from pure phase ten using two inexpensive
two-index comparisons. The same path also reaches pure phase eleven. -/
def triplingPositiveLightEntryPrice (j : ℕ) : ℕ :=
  max (2 ^ 33) (max (1048576 * triplingPositiveSmallPhaseBase 1 19 + 1)
    (max (triplingPositiveTwoIndexBase 12 1 + 1) (triplingPositiveMixedProxy (max 14 j) 1 + 1)))

/-- Any paid two-index bridges at the three entry indices can feed the same
full-cap prefix and protected window. -/
theorem triplingAgreement_of_lightPositiveEntry_of_bridges {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v j e : ℕ} (hv : Odd v) (hunit : v % 3 ≠ 0) (he : e ≤ 1)
    (hbridge : ∀ i : ℕ, 10 ≤ i → i ≤ 12 → triplingPositiveTwoIndexBase i v < b →
      (P (3 ^ i * v) ↔ P (3 ^ (i + 2) * v)))
    (hphase : 13 ≤ j ∨ (j = 11 ∧ e = 0)) (hraw : triplingPositiveLightEntryPrice j * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v j e) := by
  have hmin : 2 ^ 33 ≤ triplingPositiveLightEntryPrice j := le_max_left _ _
  have hsmall : 1048576 * triplingPositiveSmallPhaseBase 1 19 <
      triplingPositiveLightEntryPrice j :=
    (Nat.lt_succ_self _).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have htwo : triplingPositiveTwoIndexBase 12 1 < triplingPositiveLightEntryPrice j :=
    (Nat.lt_succ_self _).trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hproxy : triplingPositiveMixedProxy (max 14 j) 1 < triplingPositiveLightEntryPrice j :=
    (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hsmallBase : triplingPositiveSmallPhaseBase v 19 ≤
      triplingPositiveSmallPhaseBase 1 19 * v := by
    unfold triplingPositiveSmallPhaseBase
    rw [mul_one, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add hv.pos le_rfl
  have hsmallCost : 1048576 * triplingPositiveSmallPhaseBase v 19 < W b := calc
    _ ≤ (1048576 * triplingPositiveSmallPhaseBase 1 19) * v := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hsmallBase
    _ < triplingPositiveLightEntryPrice j * v := Nat.mul_lt_mul_of_pos_right hsmall hv.pos
    _ ≤ b := hraw
    _ ≤ W b := (extendedTriplingWeight_ge _).trans (hW.1 _)
  have hproxyBase : triplingPositiveMixedProxy (max 14 j) v ≤
      triplingPositiveMixedProxy (max 14 j) 1 * v := by
    unfold triplingPositiveMixedProxy
    rw [mul_one, add_mul, mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  have hproxyCost : triplingPositiveMixedProxy (max 14 j) v < b :=
    (hproxyBase.trans_lt (Nat.mul_lt_mul_of_pos_right hproxy hv.pos)).trans_le hraw
  have hstep (i : ℕ) (hlo : 10 ≤ i) (hhi : i ≤ 12) : P (3 ^ i * v) ↔ P (3 ^ (i + 2) * v) := by
    have hc : triplingPositiveTwoIndexBase i v ≤ triplingPositiveTwoIndexBase 12 1 * v := by
      unfold triplingPositiveTwoIndexBase
      rw [mul_one, add_mul, mul_assoc]
      have hpow : (3 : ℕ) ^ (i - 8) ≤ 3 ^ (12 - 8) :=
        Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hhi _)
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow))
    exact hbridge i hlo hhi ((hc.trans_lt (Nat.mul_lt_mul_of_pos_right htwo hv.pos)).trans_le hraw)
  have hnine := triplingOddNine_of_unitWithBudget hp hW hv hunit
    ((Nat.mul_le_mul_right v hmin).trans hraw) hbelow
  have hentry := triplingPositive_smallPhaseCapWindow hp hW.2.1 hv (a := 4) (z := 20)
    (by decide) (by decide) hsmallCost hbelow
  change P (9 * v) ↔ P (3 ^ 10 * v) at hentry
  have hab := hnine.symm.trans (hentry.trans ((hstep 10 (by decide) (by decide)).trans
    (hstep 12 (by decide) (by decide))))
  rcases hphase with hh | ⟨rfl, rfl⟩
  · exact hab.trans (triplingPositive_protectedPhaseWindow hp hW (i := 14) (j := j)
      (e := 0) (f := e) (by decide) hh (by decide) he hv hproxyCost hbelow)
  · have hend := triplingPositive_protectedPhaseWindow hp hW (i := 14) (j := 13) (e := 0)
      (f := 0) (by decide) (by decide) (by decide) (by decide) hv hproxyCost hbelow
    exact hab.trans (hend.trans (hstep 11 (by decide) (by decide)).symm)

theorem triplingAgreement_of_lightPositiveEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v j e : ℕ} (hv : Odd v) (hunit : v % 3 = 2) (he : e ≤ 1)
    (hphase : 13 ≤ j ∨ (j = 11 ∧ e = 0)) (hraw : triplingPositiveLightEntryPrice j * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v j e) :=
  triplingAgreement_of_lightPositiveEntry_of_bridges hp hW hv (by rw [hunit]; decide) he
    (fun _ hlo hhi hcost => triplingPositive_twoIndexBridge_of_unitTwo hp hW hlo hhi hv hunit hcost hbelow)
    hphase hraw hbelow

private def clock50LowFamily (a A b B : ℕ) : TriplingAffineCofactorFamily :=
  ⟨13122, 1037, 2 ^ 26, a, A, b, B⟩

private theorem clock50LowEntryChecked :
    (⟨0, 0, [⟨3775572, 16, 0, 4, true, 1, 16, true⟩], (16, 1)⟩ :
      TriplingAffineCofactorChart).checked (clock50LowFamily 1 0 9 8) = true := by decide

private theorem clock50LowNineChecked :
    (⟨0, 0, [⟨14751, 8, 0, 2, false, 1, 8, true⟩], (8, 1)⟩ :
      TriplingAffineCofactorChart).checked (clock50LowFamily 9 8 9 2) = true := by decide

private theorem clock50LowThreeChecked :
    (⟨0, 0, [⟨3777030, 16, 0, 4, true, 1, 16, true⟩], (16, 1)⟩ :
      TriplingAffineCofactorChart).checked (clock50LowFamily 9 8 3 2) = true := by decide

theorem triplingClock50_lowPositivePhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v R E : ℕ} (hres : v % 13122 = 1037)
    (hphase : (R = 8 ∧ E = 2) ∨ (R = 2 ∧ (E = 2 ∨ E = 1)))
    (hraw : 2 ^ 26 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (R + 3 ^ E * v) := by
  have hentry : P v ↔ P (9 * v + 8) := by
    simpa only [clock50LowFamily, one_mul, add_zero] using
      triplingAgreement_of_affineCofactorChart hp hW clock50LowEntryChecked
        hres (Nat.mod_one _).symm hraw hbelow
  rcases hphase with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · simpa only [show (3 : ℕ) ^ 2 = 9 by decide, Nat.add_comm] using hentry
  · have h := triplingAgreement_of_affineCofactorChart hp hW clock50LowNineChecked
      hres (Nat.mod_one _).symm hraw hbelow
    have hc : P (9 * v + 8) ↔ P (9 * v + 2) := h
    simpa only [show (3 : ℕ) ^ 2 = 9 by decide, Nat.add_comm] using hentry.trans hc
  · have h := triplingAgreement_of_affineCofactorChart hp hW clock50LowThreeChecked
      hres (Nat.mod_one _).symm hraw hbelow
    have hc : P (9 * v + 8) ↔ P (3 * v + 2) := h
    simpa only [pow_one, Nat.add_comm] using hentry.trans hc

def triplingClockFiftyShallowOffset (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 8 else 1 + (50 - triplingUpperHalvingClock D) % 2

def triplingClockFiftyShallowExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 2 else
    triplingUpperHalvingExcess D + (50 - triplingUpperHalvingClock D + 1) / 2

private def fiftyShallowIndex (D : ℕ) : ℕ :=
  triplingPositiveLandingPhaseIndex (triplingClockFiftyShallowOffset D)
    (triplingClockFiftyShallowExponent D)

def triplingClockFiftyShallowPrice (D : ℕ) : ℕ :=
  let z := fiftyShallowIndex D
  if z < 4 then 2 ^ 26 else
    if 26 ≤ z ∨ z = 22 then triplingPositiveLightEntryPrice (z / 2) else
      max (2 ^ 33) (1048576 * triplingPositiveSmallPhaseBase 1 (z - 1) + 1)

private theorem fiftyReferenceClocks : ∀ D : Fin 26, 8 ≤ D.val → D.val ≠ 20 → D.val ≠ 21 →
    triplingUpperHalvingClock D.val ≤ 50 := by decide

theorem triplingClockFiftyShallowLanding {D u v : ℕ} (hmin : 8 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 50 * v) :
    shortcutStep^[50] u = triplingClockFiftyShallowOffset D +
      3 ^ triplingClockFiftyShallowExponent D * v := by
  by_cases hspecial : D = 20 ∨ D = 21
  · have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (50 + 0 : ℕ) * (v : ℤ) := by
      exact_mod_cast hshape
    have hcert : TriplingScaledClockReplay D 50 0 2 8 1 := by
      rcases hspecial with rfl | rfl <;> decide
    have h := triplingRationalReplay_scaled (m := D) (k := 0) (E := 2) (A := 8)
      (by omega) hx hcert.1 hcert.2
    simpa only [pow_zero, one_mul, triplingClockFiftyShallowOffset,
      triplingClockFiftyShallowExponent, ite_eq_left hspecial] using h
  · obtain ⟨profile⟩ := triplingUpperHalving_landing (by omega : 2 ≤ D) (by omega : D ≤ 42)
    have hclock := fiftyReferenceClocks ⟨D, by omega⟩ hmin
      (fun h => hspecial (Or.inl h)) (fun h => hspecial (Or.inr h))
    simpa only [triplingClockFiftyShallowOffset, triplingClockFiftyShallowExponent,
      ite_eq_right hspecial] using triplingUpperHalving_lift_afterPositive profile hclock hshape

private theorem fiftyShallowBudgetCheck : ∀ D : Fin 26, 8 ≤ D.val →
    3 ^ D.val * triplingClockFiftyShallowPrice D.val ≤ 2 ^ (D.val + 47) := by decide

private theorem fiftyShallowPrice {d D u v : ℕ} (hmin : 8 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 50 * v) :
    triplingClockFiftyShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := fiftyShallowBudgetCheck ⟨D, by omega⟩ hmin
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D + 47 ≤ d + 50))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 50) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem fiftyShallowPhases : ∀ D : Fin 26, 8 ≤ D.val →
    (fiftyShallowIndex D.val < 4 ∧
      ((triplingClockFiftyShallowOffset D.val = 8 ∧ triplingClockFiftyShallowExponent D.val = 2) ∨
        (triplingClockFiftyShallowOffset D.val = 2 ∧
          (triplingClockFiftyShallowExponent D.val = 2 ∨ triplingClockFiftyShallowExponent D.val = 1)))) ∨
    ((triplingClockFiftyShallowOffset D.val = 1 ∨ triplingClockFiftyShallowOffset D.val = 2) ∧
      4 ≤ fiftyShallowIndex D.val) := by decide

private theorem fiftyLandingLabel {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {v R E : ℕ} (hv : Odd v)
    (hR : R = 1 ∨ R = 2) (hindex : 4 ≤ triplingPositiveLandingPhaseIndex R E) :
    P (R + 3 ^ E * v) ↔ P (triplingMixedPhaseLabel v
      (triplingPositiveLandingPhaseIndex R E / 2) (triplingPositiveLandingPhaseIndex R E % 2)) := by
  rcases hR with rfl | rfl
  · change 4 ≤ 2 * (E - 1) at hindex
    change P (1 + 3 ^ E * v) ↔ P (triplingMixedPhaseLabel v
      ((2 * (E - 1)) / 2) ((2 * (E - 1)) % 2))
    rw [show (2 * (E - 1)) / 2 = E - 1 by omega, show (2 * (E - 1)) % 2 = 0 by omega]
    simpa only [pow_zero, one_mul, Nat.zero_mod] using
      (triplingRationalBridgePhase hp (n := 0) (E := E) (i := E - 1) hv (by omega))
  · change 4 ≤ 2 * (E - 2) + 1 at hindex
    change P (2 + 3 ^ E * v) ↔ P (triplingMixedPhaseLabel v
      ((2 * (E - 2) + 1) / 2) ((2 * (E - 2) + 1) % 2))
    rw [show (2 * (E - 2) + 1) / 2 = E - 2 by omega,
      show (2 * (E - 2) + 1) % 2 = 1 by omega]
    change P (2 + 3 ^ E * v) ↔ P (2 + 3 ^ (E - 2 + 2) * v)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ E)]

private theorem fiftyShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {D b v : ℕ} (hDlo : 8 ≤ D) (hDhi : D ≤ 25) (hv : Odd v) (hres : v % 13122 = 1037)
    (hbudget : triplingClockFiftyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingClockFiftyShallowOffset D + 3 ^ triplingClockFiftyShallowExponent D * v) := by
  rcases fiftyShallowPhases ⟨D, by omega⟩ hDlo with ⟨hlo, hR⟩ | ⟨hR, hindex⟩
  · have hprice : 2 ^ 26 * v ≤ b := by
      simpa only [triplingClockFiftyShallowPrice, ite_eq_left hlo] using hbudget
    exact triplingClock50_lowPositivePhase hp hW hres hR hprice hbelow
  · let z := fiftyShallowIndex D
    have hnlo : ¬ fiftyShallowIndex D < 4 := not_lt_of_ge hindex
    have hunit : v % 3 = 2 := by
      rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 13122), hres]
    by_cases hlight : 26 ≤ fiftyShallowIndex D ∨ fiftyShallowIndex D = 22
    · have hprice : triplingPositiveLightEntryPrice (z / 2) * v ≤ b := by
        simpa only [triplingClockFiftyShallowPrice, ite_eq_right hnlo, ite_eq_left hlight] using hbudget
      have hphase : 13 ≤ z / 2 ∨ (z / 2 = 11 ∧ z % 2 = 0) := by omega
      have hc := triplingAgreement_of_lightPositiveEntry hp hW hv hunit
        (show z % 2 ≤ 1 by omega) hphase hprice hbelow
      exact hc.trans (fiftyLandingLabel hp hv hR hindex).symm
    · have hprice : max (2 ^ 33) (1048576 * triplingPositiveSmallPhaseBase 1 (z - 1) + 1) * v ≤ b := by
        simpa only [triplingClockFiftyShallowPrice, ite_eq_right hnlo, ite_eq_right hlight] using hbudget
      exact triplingAgreement_of_pricedPositiveLanding hp hW hv (by rw [hunit]; decide) hR hindex
        (le_max_left _ _) ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) hprice hbelow

private theorem fiftyShallowLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {clock x y : ℕ} (h : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem triplingAgreement_of_clockFiftyShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 8 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 50 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 50 * v by positivity)) hshape
  have hres : v % 13122 = 1037 :=
    triplingUpperCofactorResidue (m := 8) (r := 1037) (by omega) (by decide) hshape hv (by decide)
  have hland := triplingClockFiftyShallowLanding hDlo hDhi hshape
  have hlow := (fiftyShallowLabel hp (shortcutFork_halvings d u)).trans (fiftyShallowLabel hp hland)
  have hhigh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 50) hphase hshape
  have hcore := fiftyShallowComparison hp hW hDlo hDhi hv hres
    (fiftyShallowPrice hDlo hDhi hphase hshape) hbelow
  exact hlow.trans (hcore.symm.trans hhigh.symm)

private theorem fiftyEarlierCutoffs : ∀ D : Fin 8, ∀ phase : Bool, 5 ≤ D.val →
    triplingUpperEvenHelperThreshold (D.val - 3 + phase.toNat) D.val ≤ 50 := by decide

theorem triplingClockFiftyShallowPhaseLo_of_short {d D : ℕ}
    (hD5 : 5 ≤ D) (hphase : D = d + 2 ∨ D = d + 3)
    (hshort : 50 < triplingUpperEvenHelperThreshold d D) : 8 ≤ D := by
  by_contra! h
  rcases hphase with hphase | hphase
  · have hd : D - 3 + true.toNat = d := by simp; omega
    have hb := fiftyEarlierCutoffs ⟨D, h⟩ true hD5
    change triplingUpperEvenHelperThreshold (D - 3 + true.toNat) D ≤ 50 at hb
    rw [hd] at hb
    exact (not_lt_of_ge hb) hshort
  · have hd : D - 3 + false.toNat = d := by simp; omega
    have hb := fiftyEarlierCutoffs ⟨D, h⟩ false hD5
    change triplingUpperEvenHelperThreshold (D - 3 + false.toNat) D ≤ 50 at hb
    rw [hd] at hb
    exact (not_lt_of_ge hb) hshort

#print axioms triplingPositive_twoIndexBridge_of_unitTwo
#print axioms triplingAgreement_of_lightPositiveEntry_of_bridges
#print axioms triplingAgreement_of_lightPositiveEntry
#print axioms triplingClock50_lowPositivePhase
#print axioms triplingClockFiftyShallowLanding
#print axioms triplingAgreement_of_clockFiftyShallow
#print axioms triplingClockFiftyShallowPhaseLo_of_short

end CollatzConjecture
