import Collatz.Ledger.TriplingClockFiftyShallow
import Collatz.Ledger.TriplingClockFortyNineLow

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 600000

private theorem twoIndexNineResidue_check {i r : ℕ} (hlo : 10 ≤ i) (hhi : i ≤ 12)
    (hr : r < 9) (h1 : r ≠ 1) (h3 : r ≠ 3) :
    let m := 3 ^ (i - 8) * 9
    triplingPositiveTwoIndexBase i r % m ≠ 1 % m ∧
      triplingPositiveTwoIndexBase i r % m ≠ 4782952 % m := by
  interval_cases i <;> interval_cases r <;> first | contradiction | decide

/-- The first three light bridges also work for the ternary residue four,
and in fact for every residue mod nine outside the two charged possibilities. -/
theorem triplingPositive_twoIndexBridge_of_modNine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b i v : ℕ} (hlo : 10 ≤ i) (hhi : i ≤ 12) (hv : Odd v)
    (h1 : v % 9 ≠ 1) (h3 : v % 9 ≠ 3) (hcost : triplingPositiveTwoIndexBase i v < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ i * v) ↔ P (3 ^ (i + 2) * v) := by
  let q := (3 : ℕ) ^ (i - 8)
  let m := q * 9
  have hr : Nat.ModEq 9 v (v % 9) := by simp [Nat.ModEq]
  have hbase : Nat.ModEq m (triplingPositiveTwoIndexBase i v) (triplingPositiveTwoIndexBase i (v % 9)) := by
    have h := ((hr.mul_left' q).mul_left (2 ^ 21)).add_left 10
    simpa only [triplingPositiveTwoIndexBase, m, q] using h
  have hdiv : m ∣ 4782969 := by dsimp only [m, q]; interval_cases i <;> decide
  obtain ⟨ha1, ha17⟩ := twoIndexNineResidue_check hlo hhi (Nat.mod_lt v (by decide)) h1 h3
  have hav (r : ℕ) (h : triplingPositiveTwoIndexBase i (v % 9) % m ≠ r % m) :
      triplingPositiveTwoIndexBase i v % 4782969 ≠ r := by
    intro he
    apply h
    rw [← hbase, ← Nat.mod_mod_of_dvd (triplingPositiveTwoIndexBase i v) hdiv, he]
  exact triplingPositive_twoIndexBridge hp hW hlo hv hcost (hav _ ha1) (hav _ ha17) hbelow

def triplingClockFortyNineShallowOffset (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 5 else 1 + (49 - triplingUpperHalvingClock D) % 2

def triplingClockFortyNineShallowExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 1 else
    triplingUpperHalvingExcess D + (49 - triplingUpperHalvingClock D + 1) / 2

private def fortyNineIndex (D : ℕ) : ℕ :=
  triplingPositiveLandingPhaseIndex (triplingClockFortyNineShallowOffset D)
    (triplingClockFortyNineShallowExponent D)

def triplingClockFortyNineShallowPrice (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 25 then 2 ^ 28 else
    if D = 23 ∨ D = 24 then 0 else
      if D = 14 then triplingPositiveLightEntryPrice 11 else
        if D ≤ 10 then triplingPositiveLightEntryPrice (fortyNineIndex D / 2) else
          max (2 ^ 33) (1048576 * triplingPositiveSmallPhaseBase 1 (fortyNineIndex D - 1) + 1)

private theorem fortyNineReferenceClocks : ∀ D : Fin 26, 2 ≤ D.val → D.val ≠ 20 → D.val ≠ 21 →
    triplingUpperHalvingClock D.val ≤ 49 := by decide

theorem triplingClockFortyNineShallowLanding {D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 49 * v) :
    shortcutStep^[49] u = triplingClockFortyNineShallowOffset D +
      3 ^ triplingClockFortyNineShallowExponent D * v := by
  by_cases hspecial : D = 20 ∨ D = 21
  · have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (49 + 0 : ℕ) * (v : ℤ) := by
      exact_mod_cast hshape
    have hcert : TriplingScaledClockReplay D 49 0 1 5 1 := by
      rcases hspecial with rfl | rfl <;> decide
    have h := triplingRationalReplay_scaled (m := D) (k := 0) (E := 1) (A := 5)
      (by omega) hx hcert.1 hcert.2
    simpa only [pow_zero, one_mul, triplingClockFortyNineShallowOffset,
      triplingClockFortyNineShallowExponent, ite_eq_left hspecial] using h
  · obtain ⟨profile⟩ := triplingUpperHalving_landing hmin (by omega : D ≤ 42)
    have hclock := fortyNineReferenceClocks ⟨D, by omega⟩ hmin
      (fun h => hspecial (Or.inl h)) (fun h => hspecial (Or.inr h))
    simpa only [triplingClockFortyNineShallowOffset, triplingClockFortyNineShallowExponent,
      ite_eq_right hspecial] using triplingUpperHalving_lift_afterPositive profile hclock hshape

private theorem fortyNineBudgetCheck : ∀ D : Fin 26, 2 ≤ D.val →
    3 ^ D.val * triplingClockFortyNineShallowPrice D.val ≤ 2 ^ (D.val + 46) := by decide

private theorem fortyNineShallowPrice {d D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 49 * v) :
    triplingClockFortyNineShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := fortyNineBudgetCheck ⟨D, by omega⟩ hmin
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D + 46 ≤ d + 49))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 49) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem fortyNineHighPhases : ∀ D : Fin 11, 2 ≤ D.val →
    triplingClockFortyNineShallowOffset D.val = 1 ∧
    13 ≤ triplingClockFortyNineShallowExponent D.val - 1 := by decide

private theorem fortyNineMiddlePhases : ∀ D : Fin 26,
    (11 ≤ D.val ∧ D.val ≠ 14 ∧ ¬ (D.val = 20 ∨ D.val = 21 ∨ D.val = 25) ∧ ¬ (D.val = 23 ∨ D.val = 24)) →
    (triplingClockFortyNineShallowOffset D.val = 1 ∨ triplingClockFortyNineShallowOffset D.val = 2) ∧
      4 ≤ fortyNineIndex D.val := by decide

private theorem fortyNinePureLanding {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {E v : ℕ} (hE : 1 ≤ E) (hv : Odd v) :
    P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
  have h := triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)
  simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using h

private theorem fortyNinePhaseFourteen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hunit : v % 3 ≠ 0) (h1 : v % 9 ≠ 1) (h3 : v % 9 ≠ 3)
    (hbudget : triplingPositiveLightEntryPrice 11 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 3 ^ 12 * v) := by
  have hentry := triplingAgreement_of_lightPositiveEntry_of_bridges hp hW hv hunit (by decide : 0 ≤ 1)
    (fun _ hlo hhi hc => triplingPositive_twoIndexBridge_of_modNine hp hW hlo hhi hv h1 h3 hc hbelow)
    (Or.inr ⟨rfl, rfl⟩ : 13 ≤ (11 : ℕ) ∨ (11 = 11 ∧ 0 = 0)) hbudget hbelow
  have hbound : 19 + 2 ^ 14 * (3 ^ 6 * v) ≤ (19 + 2 ^ 14 * 3 ^ 6) * v := by
    rw [add_mul, ← mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  have hcost : 19 + 2 ^ 14 * (3 ^ 6 * v) < b :=
    hbound.trans_lt ((Nat.mul_lt_mul_of_pos_right (by decide) hv.pos).trans_le hbudget)
  have hmixed := triplingPositive_nextFromMixedOfPrice hp hW (i := 10) (by decide) hv hcost hbelow
  simpa only [triplingMixedPhaseLabel, ite_true, ite_false, show (1 : ℕ) ≠ 0 by decide] using
    hentry.trans hmixed.symm

private theorem fortyNineComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hDlo : 2 ≤ D) (hDhi : D ≤ 25) (hv : Odd v) (hr : v % 9 = 4)
    (hbudget : triplingClockFortyNineShallowPrice D * v ≤ b)
    (hlow : D = 20 ∨ D = 21 ∨ D = 25 →
      2 ^ 28 * v ≤ b →
      (P v ↔ P (triplingClockFortyNineShallowOffset D + 3 ^ triplingClockFortyNineShallowExponent D * v)))
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingClockFortyNineShallowOffset D + 3 ^ triplingClockFortyNineShallowExponent D * v) := by
  by_cases hlowCase : D = 20 ∨ D = 21 ∨ D = 25
  · exact hlow hlowCase (by simpa only [triplingClockFortyNineShallowPrice, ite_eq_left hlowCase] using hbudget)
  by_cases hfree : D = 23 ∨ D = 24
  · rcases hfree with rfl | rfl <;>
      change P v ↔ P (1 + 3 ^ 1 * v) <;>
      simpa only [Nat.sub_self, pow_zero, one_mul] using (fortyNinePureLanding hp (E := 1) (by decide) hv).symm
  have hunit : v % 3 ≠ 0 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 9), hr]
    decide
  have h1 : v % 9 ≠ 1 := by rw [hr]; decide
  have h3 : v % 9 ≠ 3 := by rw [hr]; decide
  by_cases h14 : D = 14
  · subst D
    exact fortyNinePhaseFourteen hp hW hv hunit h1 h3 hbudget hbelow
  by_cases hhigh : D ≤ 10
  · obtain ⟨hR, hE⟩ := fortyNineHighPhases ⟨D, by omega⟩ hDlo
    change triplingClockFortyNineShallowOffset D = 1 at hR
    change 13 ≤ triplingClockFortyNineShallowExponent D - 1 at hE
    let E := triplingClockFortyNineShallowExponent D
    have hi : fortyNineIndex D / 2 = E - 1 := by
      simp only [fortyNineIndex, triplingPositiveLandingPhaseIndex, hR, ite_true, E]
      omega
    have hprice : triplingPositiveLightEntryPrice (E - 1) * v ≤ b := by
      rw [← hi]
      simpa only [triplingClockFortyNineShallowPrice, ite_eq_right hlowCase, ite_eq_right hfree,
        ite_eq_right h14, ite_eq_left hhigh] using hbudget
    have hentry := triplingAgreement_of_lightPositiveEntry_of_bridges hp hW hv hunit (by decide : 0 ≤ 1)
      (fun _ hlo hhi hc => triplingPositive_twoIndexBridge_of_modNine hp hW hlo hhi hv h1 h3 hc hbelow)
      (Or.inl hE) hprice hbelow
    rw [hR]
    exact hentry.trans (fortyNinePureLanding hp (E := E) (by omega) hv).symm
  have hD11 : 11 ≤ D := by omega
  obtain ⟨hR, hindex⟩ :=
    fortyNineMiddlePhases ⟨D, by omega⟩ ⟨hD11, h14, hlowCase, hfree⟩
  have hprice : max (2 ^ 33) (1048576 * triplingPositiveSmallPhaseBase 1 (fortyNineIndex D - 1) + 1) * v ≤ b := by
    simpa only [triplingClockFortyNineShallowPrice, ite_eq_right hlowCase, ite_eq_right hfree,
      ite_eq_right h14, ite_eq_right hhigh] using hbudget
  exact triplingAgreement_of_pricedPositiveLanding hp hW hv hunit hR hindex
    (le_max_left _ _) ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) hprice hbelow

private theorem fortyNineShallowLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {clock x y : ℕ} (h : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The uniform shallow split at clock 49. Only the two distinct low
landing values are supplied separately by an affordable affine path. -/
theorem triplingAgreement_of_clockFortyNineShallowOfLow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 2 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 49 * v) (hv : Odd v)
    (hlow : D = 20 ∨ D = 21 ∨ D = 25 →
      2 ^ 28 * v ≤ 2 ^ d * u →
      (P v ↔ P (triplingClockFortyNineShallowOffset D + 3 ^ triplingClockFortyNineShallowExponent D * v)))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 49 * v by positivity)) hshape
  have hres : v % 18 = 13 :=
    triplingUpperCofactorResidue (m := 2) (r := 13) (by omega) (by decide) hshape hv (by decide)
  have hr : v % 9 = 4 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 18), hres]
  have hland := triplingClockFortyNineShallowLanding hDlo hDhi hshape
  have hlowward := (fortyNineShallowLabel hp (shortcutFork_halvings d u)).trans (fortyNineShallowLabel hp hland)
  have hhigh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 49) hphase hshape
  have hcore := fortyNineComparison hp hW hDlo hDhi hv hr (fortyNineShallowPrice hDlo hDhi hphase hshape) hlow hbelow
  exact hlowward.trans (hcore.symm.trans hhigh.symm)

/-- Every shallow phase at clock 49 closes, including the first phases of
the earlier signed cutoff. -/
theorem triplingAgreement_of_clockFortyNineShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 2 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 49 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases hlow : D = 20 ∨ D = 21 ∨ D = 25
  · exact triplingAgreement_of_clockFortyNineLow hp hW hlow hphase hshape hv hbelow
  · exact triplingAgreement_of_clockFortyNineShallowOfLow hp hW hDlo hDhi hphase hshape hv
      (fun hcase => (hlow hcase).elim) hbelow

#print axioms triplingPositive_twoIndexBridge_of_modNine
#print axioms triplingClockFortyNineShallowLanding
#print axioms triplingAgreement_of_clockFortyNineShallowOfLow
#print axioms triplingAgreement_of_clockFortyNineShallow

end CollatzConjecture
