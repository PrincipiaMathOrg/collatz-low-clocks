import Collatz.Ledger.TriplingClockSixtyOneReturn
import Collatz.Ledger.TriplingOddNineBudget
import Collatz.Ledger.TriplingPositiveClockOffset

namespace CollatzConjecture

open Function

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

private theorem shallowBandLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {clock x y : ℕ} (h : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem shallowBandWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v z : ℕ} (hv : Odd v) (hunit : v % 3 ≠ 0) (hz : 4 < z) (hmax : z ≤ 18)
    (hbudget : 2 ^ 36 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v (z / 2) (z % 2)) := by
  have hvpos := hv.pos
  have hpow : (3 : ℕ) ^ ((z - 1) / 2 - 1) ≤ 2187 :=
    Nat.pow_le_pow_right (by decide) (by omega : (z - 1) / 2 - 1 ≤ 7)
  have hbase : triplingPositiveSmallPhaseBase v (z - 1) ≤ 1 + 52488 * v := by
    have hf : (if (z - 1) % 2 = 0 then 12 else 24 : ℕ) ≤ 24 := by split_ifs <;> decide
    calc
      _ ≤ 1 + 24 * (2187 * v) :=
        Nat.add_le_add_left (Nat.mul_le_mul hf (Nat.mul_le_mul_right v hpow)) 1
      _ = _ := by ring
  have hprice : 1048576 * triplingPositiveSmallPhaseBase v (z - 1) < W b :=
    (Nat.mul_le_mul_left _ hbase).trans_lt
      ((show 1048576 * (1 + 52488 * v) < 2 ^ 36 * v by norm_num; omega).trans_le
        (hbudget.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))
  have hwindow := triplingPositive_smallPhaseCapWindow hp hW.2.1 hv
    (a := 4) (by decide) hz hprice hbelow
  change P (9 * v) ↔ P (triplingMixedPhaseLabel v (z / 2) (z % 2)) at hwindow
  have hnine := triplingOddNine_of_unitWithBudget hp hW hv hunit
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 33 ≤ 2 ^ 36)).trans hbudget) hbelow
  exact hnine.symm.trans hwindow

/-- Odd-unit comparison from a positive landing with offset one or two. -/
theorem triplingAgreement_of_positiveShallowLanding {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v R E : ℕ} (hv : Odd v) (hunit : v % 3 ≠ 0) (hR : R = 1 ∨ R = 2)
    (hElo : 4 ≤ E) (hEhi : E ≤ 10) (hbudget : 2 ^ 36 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (R + 3 ^ E * v) := by
  rcases hR with rfl | rfl
  · have hwindow := shallowBandWindow hp hW hv hunit (z := 2 * (E - 1)) (by omega)
      (by omega) hbudget hbelow
    rw [show (2 * (E - 1)) / 2 = E - 1 by omega, show (2 * (E - 1)) % 2 = 0 by omega] at hwindow
    have hlabel := triplingRationalBridgePhase hp (n := 0) (E := E) (i := E - 1) hv (by omega)
    simp only [pow_zero, one_mul, Nat.zero_mod] at hlabel
    exact hwindow.trans hlabel.symm
  · have hwindow := shallowBandWindow hp hW hv hunit (z := 2 * (E - 2) + 1) (by omega)
      (by omega) hbudget hbelow
    rw [show (2 * (E - 2) + 1) / 2 = E - 2 by omega,
      show (2 * (E - 2) + 1) % 2 = 1 by omega] at hwindow
    change P v ↔ P (2 + 3 ^ (E - 2 + 2) * v) at hwindow
    simpa only [Nat.sub_add_cancel (show 2 ≤ E by omega)] using hwindow

private theorem shallowClock57Seed {D : ℕ} (hlo : 20 ≤ D) (hhi : D ≤ 25) :
    ∃ A E : ℕ, ((A = 1 ∧ (E = 4 ∨ E = 5)) ∨ (A = 2 ∧ E = 9)) ∧
      (shortcutRationalNumeratorStep ((3 : ℤ) ^ D))^[57] 1 = 3 ^ D * (A : ℤ) ∧
      shortcutRationalOddCount ((3 : ℤ) ^ D) 57 1 = D + E := by
  interval_cases D
  · exact ⟨1, 4, Or.inl ⟨rfl, Or.inl rfl⟩, by decide, by decide⟩
  · exact ⟨1, 4, Or.inl ⟨rfl, Or.inl rfl⟩, by decide, by decide⟩
  · exact ⟨2, 9, Or.inr ⟨rfl, rfl⟩, by decide, by decide⟩
  · exact ⟨1, 5, Or.inl ⟨rfl, Or.inr rfl⟩, by decide, by decide⟩
  · exact ⟨1, 5, Or.inl ⟨rfl, Or.inr rfl⟩, by decide, by decide⟩
  · exact ⟨1, 4, Or.inl ⟨rfl, Or.inl rfl⟩, by decide, by decide⟩

private def shallowSuffixExponent (j A E : ℕ) : ℕ :=
  E + if A = 1 then (j + 1) / 2 else j / 2

private theorem shallowBandSuffix {j A E : ℕ} (hj : j ≤ 3)
    (hseed : (A = 1 ∧ (E = 4 ∨ E = 5)) ∨ (A = 2 ∧ E = 9)) :
    (shortcutStep^[j] A = 1 ∨ shortcutStep^[j] A = 2) ∧
      4 ≤ shallowSuffixExponent j A E ∧ shallowSuffixExponent j A E ≤ 10 ∧
      shortcutSlope j A * 3 ^ E = 3 ^ shallowSuffixExponent j A E := by
  rcases hseed with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases j <;> decide

/-- The three 57-clock reference families and at most three further positive
shortcuts give all landings in the shallow band. -/
theorem triplingClockPositiveShallowLanding {D g u v : ℕ}
    (hDlo : 20 ≤ D) (hDhi : D ≤ 25) (hglo : 57 ≤ g) (hghi : g ≤ 60)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) :
    ∃ R E : ℕ, (R = 1 ∨ R = 2) ∧ 4 ≤ E ∧ E ≤ 10 ∧ shortcutStep^[g] u = R + 3 ^ E * v := by
  obtain ⟨A, E, hseed, hland, hodds⟩ := shallowClock57Seed hDlo hDhi
  let j := g - 57
  have hj : j ≤ 3 := by dsimp [j]; omega
  have hgj : g = 57 + j := by dsimp [j]; omega
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (57 + 0 : ℕ) * ((2 ^ j * v : ℕ) : ℤ) := by
    have h : (3 : ℕ) ^ D * u = 1 + 2 ^ (57 + 0 : ℕ) * (2 ^ j * v) := by
      rw [hshape, hgj, pow_add]
      ring
    exact_mod_cast h
  have hbase := triplingRationalReplay_scaled (m := D) (k := 0) (g := 57) (E := E) (A := A)
    (by omega) hx (by simpa only [Nat.sub_zero] using hland)
    (by simpa only [Nat.sub_zero] using hodds)
  rw [pow_zero, one_mul] at hbase
  obtain ⟨hR, hElo, hEhi, hslope⟩ := shallowBandSuffix hj hseed
  refine ⟨shortcutStep^[j] A, shallowSuffixExponent j A E, hR, hElo, hEhi, ?_⟩
  rw [show g = j + 57 by omega, iterate_add_apply, hbase,
    show A + 3 ^ E * (2 ^ j * v) = A + 2 ^ j * (3 ^ E * v) by ring,
    shortcutIterate_add_pow, ← mul_assoc, hslope]

private theorem shallowBandPrice {d D g u v : ℕ} (hDhi : D ≤ 25) (hglo : 57 ≤ g)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ g * v) :
    2 ^ 36 * v ≤ 2 ^ d * u := by
  have hpow : (3 : ℕ) ^ D ≤ 2 ^ (D + 16) := by
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ (25 - D)) _ (by positivity)
    calc
      _ ≤ 3 ^ D * 3 ^ (25 - D) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3 ^ 25 := by rw [← pow_add, Nat.add_sub_of_le hDhi]
      _ ≤ 2 ^ 41 := by decide
      _ = _ := by rw [← pow_add, show D + 16 + (25 - D) = 41 by omega]
  have hcoef : 3 ^ D * 2 ^ 36 ≤ 2 ^ (d + g) := by
    calc
      _ ≤ 2 ^ (D + 16) * 2 ^ 36 := Nat.mul_le_mul_right _ hpow
      _ = 2 ^ (D + 16 + 36) := by rw [pow_add (2 : ℕ) (D + 16) 36]
      _ ≤ 2 ^ (d + g) := Nat.pow_le_pow_right (by decide) (by omega)
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + g) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

/-- The positive shallow profiles return throughout the four-clock band. -/
theorem triplingAgreement_of_clockPositiveShallowBand {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D g u v : ℕ} (hDlo : 20 ≤ D) (hDhi : D ≤ 25) (hglo : 57 ≤ g) (hghi : g ≤ 60)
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
  obtain ⟨R, E, hR, hElo, hEhi, hlanding⟩ :=
    triplingClockPositiveShallowLanding hDlo hDhi hglo hghi hshape
  have hlow := (shallowBandLabel hp (shortcutFork_halvings d u)).trans (shallowBandLabel hp hlanding)
  have hhigh := triplingUpperHalving_upperLabel hp hu (by omega) hphase hshape
  have hcore := triplingAgreement_of_positiveShallowLanding hp hW hv hunit hR hElo hEhi
    (shallowBandPrice hDhi hglo hphase hshape) hbelow
  exact hlow.trans (hcore.symm.trans hhigh.symm)

#print axioms triplingAgreement_of_positiveShallowLanding
#print axioms triplingClockPositiveShallowLanding
#print axioms triplingAgreement_of_clockPositiveShallowBand

end CollatzConjecture
