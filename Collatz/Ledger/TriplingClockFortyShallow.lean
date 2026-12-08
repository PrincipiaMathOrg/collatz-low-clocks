import Collatz.Ledger.TriplingClockFortyShallowEntry
import Collatz.Ledger.TriplingClockFortyMiddleShallow
import Collatz.Ledger.TriplingClockFortyLateShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

private theorem clock40ShallowLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n x y : ℕ} (h : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock40FirstLanding {D E u v : ℕ} (hcert : TriplingScaledClockReplay D 40 0 E 2 1)
    (hshape : 3 ^ D * u = 1 + 2 ^ 40 * v) : shortcutStep^[40] u = 2 + 3 ^ E * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (40 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (by omega : 0 ≤ D) hx hcert.1 hcert.2

private theorem clock40FirstBudget {d D u v C : ℕ} (hcost : 3 ^ D * C ≤ 2 ^ 40)
    (hshape : 3 ^ D * u = 1 + 2 ^ 40 * v) : C * v ≤ 2 ^ d * u := by
  have hcoef := hcost.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 40 ≤ d + 40))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 40) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private def clock40LateDenominatorExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 5 else if D = 23 ∨ D = 24 then 3 else if D = 25 then 4 else 0

private theorem clock40LateReference : ∀ D : Fin 26, 19 ≤ D.val →
    clock40LateDenominatorExponent D.val ≤ D.val ∧
      triplingClockFortyLateShallowDivisor D.val = 3 ^ clock40LateDenominatorExponent D.val ∧
      TriplingScaledClockReplay D.val 40 (clock40LateDenominatorExponent D.val)
        (triplingClockFortyLateShallowExponent D.val) (triplingClockFortyLateShallowOffset D.val) 1 := by decide

theorem triplingClockFortyLateShallowLanding {D u v : ℕ} (hlo : 19 ≤ D) (hhi : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 40 * v) :
    shortcutStep^[40] u = (triplingClockFortyLateShallowOffset D +
      3 ^ triplingClockFortyLateShallowExponent D * v) / triplingClockFortyLateShallowDivisor D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (40 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hd, hland, hodds⟩ := clock40LateReference ⟨D, by omega⟩ hlo
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [hd, ← h, Nat.mul_div_cancel_left _ (by positivity)]

/-- All shallow phases, using cheap positive windows or the common late prefix. -/
theorem triplingAgreement_of_clockFortyShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 2 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 40 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 40 * v by positivity)) hshape
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 40) hphase hshape
  have hl := clock40ShallowLabel hp (shortcutFork_halvings d u)
  have hcmp : P v ↔ P (shortcutStep^[40] u) := by
    by_cases hlate : 19 ≤ D
    · rw [triplingClockFortyLateShallowLanding hlate hDhi hshape]
      exact triplingClockFortyLateShallowComparison hp hW hlate hDhi hshape hv
        (triplingClockFortyLateShallowBudget hlate hDhi hphase hshape) hbelow
    by_cases hmiddle : 4 ≤ D
    · rw [triplingClockFortyMiddleShallowLanding hmiddle (by omega) hshape]
      exact triplingClockFortyMiddleShallowComparison hp hW hmiddle (by omega) hshape hv
        (triplingClockFortyMiddleShallowBudget hmiddle (by omega) hphase hshape) hbelow
    have hcases : D = 2 ∨ D = 3 := by omega
    rcases hcases with rfl | rfl
    · have hr : v % 18 = 5 :=
        triplingUpperCofactorResidue (m := 2) (r := 5) (by decide) (by decide) hshape hv (by decide)
      have h9 : v % 9 = 5 := by rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 18), hr]
      rw [clock40FirstLanding (E := 19) (by decide) hshape]
      exact triplingClock40_shallowFirst hp hW hv h9 (clock40FirstBudget (by decide) hshape) hbelow
    · have hr : v % 54 = 5 :=
        triplingUpperCofactorResidue (m := 3) (r := 5) (by decide) (by decide) hshape hv (by decide)
      rw [clock40FirstLanding (E := 18) (by decide) hshape]
      exact triplingClock40_shallowThird hp hW hv hr (clock40FirstBudget (by decide) hshape) hbelow
  exact hl.trans ((clock40ShallowLabel hp (n := 40) (x := u) rfl).trans (hcmp.symm.trans hh.symm))

#print axioms triplingClockFortyLateShallowLanding
#print axioms triplingAgreement_of_clockFortyShallow

end CollatzConjecture

