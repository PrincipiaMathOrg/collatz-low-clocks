import Collatz.Ledger.TriplingClockFiftySixShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

private theorem fiftyFiveSixSeventeenReference {g : ℕ} (hglo : 55 ≤ g) (hghi : g ≤ 56) :
    ∃ R E : ℕ, (R = 1 ∨ R = 2) ∧ 4 ≤ triplingPositiveLandingPhaseIndex R E ∧
      1048576 * triplingPositiveSmallPhaseBase 1 (triplingPositiveLandingPhaseIndex R E - 1) <
        2 ^ 38 ∧
      (shortcutRationalNumeratorStep ((3 : ℤ) ^ 17))^[g] 1 = 3 ^ 17 * (R : ℤ) ∧
      shortcutRationalOddCount ((3 : ℤ) ^ 17) g 1 = 17 + E := by
  interval_cases g
  · exact ⟨1, 11, Or.inl rfl, by decide, by decide, by decide, by decide⟩
  · exact ⟨2, 12, Or.inr rfl, by decide, by decide, by decide, by decide⟩

private theorem fiftyFiveSixSeventeenLabel {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {clock x y : ℕ}
    (h : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The shallow phase `D = 17` also uses the priced positive landing at
clocks 55 and 56, funded by `2 ^ 38 * v`. -/
theorem triplingAgreement_of_clockFiftyFiveSixSeventeen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d g u v : ℕ} (hglo : 55 ≤ g) (hghi : g ≤ 56)
    (hphase : 17 = d + 2 ∨ 17 = d + 3) (hshape : 3 ^ 17 * u = 1 + 2 ^ g * v)
    (hv : Odd v) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ g * v by positivity)) hshape
  have hmod : (1 + 2 ^ g * v) % 3 = 0 := by
    rw [← hshape]
    exact Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ (3 : ℕ) ^ 17).trans (dvd_mul_right _ _))
  have hunit : v % 3 ≠ 0 := by
    intro hv0
    have hmul : (2 ^ g * v) % 3 = 0 := by rw [Nat.mul_mod, hv0, mul_zero, Nat.zero_mod]
    rw [Nat.add_mod, hmul] at hmod
    exact (by decide : ((1 : ℕ) % 3 + 0) % 3 ≠ 0) hmod
  have hcoef : (3 : ℕ) ^ 17 * 2 ^ 38 ≤ 2 ^ (d + g) :=
    (by decide : (3 : ℕ) ^ 17 * 2 ^ 38 ≤ 2 ^ 69).trans
      (Nat.pow_le_pow_right (by decide) (by omega : 69 ≤ d + g))
  have hbudget : 2 ^ 38 * v ≤ 2 ^ d * u := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (3 : ℕ) ^ 17)
    rw [← mul_assoc, show 3 ^ 17 * (2 ^ d * u) = 2 ^ d * (3 ^ 17 * u) by ring,
      hshape, mul_add, mul_one, ← mul_assoc, ← pow_add]
    exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)
  obtain ⟨R, E, hR, hindex, hcap, href, hodds⟩ := fiftyFiveSixSeventeenReference hglo hghi
  have hx : (3 : ℤ) ^ 17 * (u : ℤ) = 1 + 2 ^ (g + 0 : ℕ) * (v : ℤ) := by
    exact_mod_cast hshape
  have hlanding : shortcutStep^[g] u = R + 3 ^ E * v := by
    simpa only [pow_zero, one_mul] using
      (triplingRationalReplay_scaled (m := 17) (k := 0) (g := g) (E := E)
        (A := R) (by omega) hx (by simpa only [Nat.sub_zero] using href)
        (by simpa only [Nat.sub_zero] using hodds))
  have hlow := (fiftyFiveSixSeventeenLabel hp (shortcutFork_halvings d u)).trans
    (fiftyFiveSixSeventeenLabel hp hlanding)
  have hhigh := triplingUpperHalving_upperLabel hp hu (by omega) hphase hshape
  have hcore := triplingAgreement_of_pricedPositiveLanding hp hW hv hunit hR hindex
    (by decide : 2 ^ 33 ≤ (2 : ℕ) ^ 38) hcap hbudget hbelow
  exact hlow.trans (hcore.symm.trans hhigh.symm)

#print axioms triplingAgreement_of_clockFiftyFiveSixSeventeen

end CollatzConjecture
