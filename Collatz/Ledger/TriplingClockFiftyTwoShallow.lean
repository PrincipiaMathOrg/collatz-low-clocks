import Collatz.Ledger.TriplingClockFiftySixShallow
import Collatz.Ledger.TriplingClockFiftyNineReturn
import Collatz.Ledger.TriplingAffineCofactorCharts
import Collatz.Ledger.TriplingUpperEvenHelper
import Collatz.Ledger.OddMergerObstruction

namespace CollatzConjecture

open Function

set_option maxRecDepth 15000
set_option maxHeartbeats 450000

private theorem positiveReferenceCycle (j : ℕ) :
    shortcutStep^[j] 1 = 1 + j % 2 ∧ shortcutSlope j 1 = 3 ^ ((j + 1) / 2) := by
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j hj _ =>
      have htwo : shortcutStep^[2] 1 = 1 := by decide
      constructor
      · rw [iterate_add_apply, htwo, hj.1, show (j + 2) % 2 = j % 2 by omega]
      · rw [show j + 2 = 2 + j by omega, shortcutSlope_add, htwo,
          show shortcutSlope 2 1 = 3 by decide, hj.2,
          show (2 + j + 1) / 2 = (j + 1) / 2 + 1 by omega, pow_succ]
        ring

/-- Once the rational reference reaches 1, every subsequent landing is
given by parity and the odd count of the two-step positive cycle. -/
theorem triplingUpperHalving_lift_afterPositive {D t E g u v : ℕ}
    (profile : TriplingUpperHalvingLanding D t E) (hclock : t ≤ g)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) :
    shortcutStep^[g] u = 1 + (g - t) % 2 + 3 ^ (E + (g - t + 1) / 2) * v := by
  have hs : 3 ^ D * u = 1 + 2 ^ (t + (g - t)) * v := by
    rwa [Nat.add_sub_of_le hclock]
  have hbase := triplingUpperHalving_lift profile hs
  have hiter : shortcutStep^[g] u = shortcutStep^[g - t] (shortcutStep^[t] u) := calc
    _ = shortcutStep^[g - t + t] u :=
      congrArg (fun clock => shortcutStep^[clock] u) (Nat.sub_add_cancel hclock).symm
    _ = _ := by rw [iterate_add_apply]
  have hcycle := positiveReferenceCycle (g - t)
  rw [hiter, hbase, shortcutIterate_add_pow, hcycle.1, hcycle.2, ← mul_assoc, ← pow_add,
    Nat.add_comm ((g - t + 1) / 2) E]

private def clock52LowFamily (multiplier : ℕ) : TriplingAffineCofactorFamily :=
  ⟨1458, 77, 2 ^ 33, multiplier, 2, 81, 2⟩

private theorem clock52LowTwoChecked :
    (⟨0, 0, [⟨39447, 10, 0, 4, false, 1, 10, true⟩,
        ⟨9858, 8, 0, 1, false, 10, 8, true⟩], (8, 1)⟩ :
      TriplingAffineCofactorChart).checked (clock52LowFamily 9) = true := by decide

private theorem clock52LowThreeChecked :
    (⟨0, 0, [⟨9858, 8, 0, 1, false, 1, 8, true⟩], (8, 1)⟩ :
      TriplingAffineCofactorChart).checked (clock52LowFamily 27) = true := by decide

/-- The low two landings join the first affordable positive window by
one or two comparisons on the same forced residue. -/
theorem triplingClock52_lowPositivePhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v E : ℕ} (hres : v % 1458 = 77) (hphase : E = 2 ∨ E = 3)
    (hraw : 2 ^ 33 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 3 ^ E * v) := by
  have ho : Odd v := Nat.odd_iff.mpr (by rw [← Nat.mod_mod_of_dvd v (by decide : 2 ∣ 1458), hres])
  have hunit : v % 3 ≠ 0 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 1458), hres]
    decide
  have hpos := triplingAgreement_of_pricedPositiveLanding hp hW (R := 2) (E := 4)
    ho hunit (Or.inr rfl) (by decide) (le_refl (2 ^ 33)) (by decide) hraw hbelow
  rw [show (3 : ℕ) ^ 4 = 81 by decide, Nat.add_comm] at hpos
  rcases hphase with rfl | rfl
  · have hentry : P (9 * v + 2) ↔ P (81 * v + 2) :=
      triplingAgreement_of_affineCofactorChart hp hW clock52LowTwoChecked hres
        (Nat.mod_one _).symm hraw hbelow
    simpa only [show (3 : ℕ) ^ 2 = 9 by decide, Nat.add_comm] using hpos.trans hentry.symm
  · have hentry : P (27 * v + 2) ↔ P (81 * v + 2) :=
      triplingAgreement_of_affineCofactorChart hp hW clock52LowThreeChecked hres
        (Nat.mod_one _).symm hraw hbelow
    simpa only [show (3 : ℕ) ^ 3 = 27 by decide, Nat.add_comm] using hpos.trans hentry.symm

def triplingClockFiftyTwoShallowOffset (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 2 else 1 + (52 - triplingUpperHalvingClock D) % 2

def triplingClockFiftyTwoShallowExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 2 else
    triplingUpperHalvingExcess D + (52 - triplingUpperHalvingClock D + 1) / 2

private def fiftyTwoShallowPhaseIndex (D : ℕ) : ℕ :=
  triplingPositiveLandingPhaseIndex (triplingClockFiftyTwoShallowOffset D)
    (triplingClockFiftyTwoShallowExponent D)

/-- The price uses the exact last-edge coefficient and the cost of OddNine. -/
def triplingClockFiftyTwoShallowPrice (D : ℕ) : ℕ :=
  max (2 ^ 33) (1048576 * triplingPositiveSmallPhaseBase 1 (fiftyTwoShallowPhaseIndex D - 1) + 1)

private theorem fiftyTwoReferenceClocks : ∀ D : Fin 26, 11 ≤ D.val → D.val ≠ 20 → D.val ≠ 21 →
    triplingUpperHalvingClock D.val ≤ 52 := by decide

/-- All but two shallow phases have already reached the positive cycle.
Those two references land at 2 one step before their first visit to 1. -/
theorem triplingClockFiftyTwoShallowLanding {D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 52 * v) :
    shortcutStep^[52] u = triplingClockFiftyTwoShallowOffset D +
      3 ^ triplingClockFiftyTwoShallowExponent D * v := by
  by_cases hspecial : D = 20 ∨ D = 21
  · have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (52 + 0 : ℕ) * (v : ℤ) := by
      exact_mod_cast hshape
    have hcert : TriplingScaledClockReplay D 52 0 2 2 1 := by
      rcases hspecial with rfl | rfl <;> decide
    have h := triplingRationalReplay_scaled (m := D) (k := 0) (E := 2) (A := 2)
      (by omega) hx hcert.1 hcert.2
    simpa only [pow_zero, one_mul, triplingClockFiftyTwoShallowOffset,
      triplingClockFiftyTwoShallowExponent, if_pos hspecial] using h
  · obtain ⟨profile⟩ := triplingUpperHalving_landing (by omega : 2 ≤ D) (by omega : D ≤ 42)
    have hclock := fiftyTwoReferenceClocks ⟨D, by omega⟩ hmin
      (fun h => hspecial (Or.inl h)) (fun h => hspecial (Or.inr h))
    simpa only [triplingClockFiftyTwoShallowOffset, triplingClockFiftyTwoShallowExponent,
      if_neg hspecial] using triplingUpperHalving_lift_afterPositive profile hclock hshape

private theorem fiftyTwoShallowBudgetCheck : ∀ D : Fin 26, 11 ≤ D.val →
    3 ^ D.val * triplingClockFiftyTwoShallowPrice D.val ≤ 2 ^ (D.val + 49) := by decide

private theorem fiftyTwoShallowPrice {d D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 52 * v) :
    triplingClockFiftyTwoShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := fiftyTwoShallowBudgetCheck ⟨D, by omega⟩ hmin
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D + 49 ≤ d + 52))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 52) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem fiftyTwoShallowPhases : ∀ D : Fin 26, 11 ≤ D.val →
    (triplingClockFiftyTwoShallowOffset D.val = 1 ∨ triplingClockFiftyTwoShallowOffset D.val = 2) ∧
    (4 ≤ fiftyTwoShallowPhaseIndex D.val ∨
      (triplingClockFiftyTwoShallowOffset D.val = 2 ∧
        (triplingClockFiftyTwoShallowExponent D.val = 2 ∨
          triplingClockFiftyTwoShallowExponent D.val = 3))) := by decide

private theorem fiftyTwoShallowLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {clock x y : ℕ} (h : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The positive cycle and the low phase links cover every shallow phase
that can exceed the earlier cutoff at clock 52. -/
theorem triplingAgreement_of_clockFiftyTwoShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 52 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 52 * v by positivity)) hshape
  have hres : v % 1458 = 77 :=
    triplingUpperCofactorResidue (m := 6) (r := 77) (by omega) (by decide) hshape hv (by decide)
  have hunit : v % 3 ≠ 0 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 1458), hres]
    decide
  obtain ⟨hoff, hpos⟩ := fiftyTwoShallowPhases ⟨D, by omega⟩ hDlo
  have hmin : 2 ^ 33 ≤ triplingClockFiftyTwoShallowPrice D := le_max_left _ _
  have hbudget := fiftyTwoShallowPrice hDlo hDhi hphase hshape
  have hcore : P v ↔ P (triplingClockFiftyTwoShallowOffset D +
      3 ^ triplingClockFiftyTwoShallowExponent D * v) := by
    rcases hpos with hindex | ⟨hoffset, hexponent⟩
    · exact triplingAgreement_of_pricedPositiveLanding hp hW hv hunit hoff hindex
        hmin ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) hbudget hbelow
    · change triplingClockFiftyTwoShallowOffset D = 2 at hoffset
      rw [hoffset]
      exact triplingClock52_lowPositivePhase hp hW hres hexponent
        ((Nat.mul_le_mul_right v hmin).trans hbudget) hbelow
  have hland := triplingClockFiftyTwoShallowLanding hDlo hDhi hshape
  have hlow := (fiftyTwoShallowLabel hp (shortcutFork_halvings d u)).trans
    (fiftyTwoShallowLabel hp hland)
  have hhigh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 52) hphase hshape
  exact hlow.trans (hcore.symm.trans hhigh.symm)

private theorem fiftyTwoEarlierCutoffs : ∀ D : Fin 11, ∀ phase : Bool, 5 ≤ D.val →
    triplingUpperEvenHelperThreshold (D.val - 3 + phase.toNat) D.val ≤ 52 := by decide

theorem triplingClockFiftyTwoShallowPhaseLo_of_short {d D : ℕ}
    (hD5 : 5 ≤ D) (hphase : D = d + 2 ∨ D = d + 3)
    (hshort : 52 < triplingUpperEvenHelperThreshold d D) : 11 ≤ D := by
  by_contra! h
  rcases hphase with hphase | hphase
  · have hd : D - 3 + true.toNat = d := by simp; omega
    have hb := fiftyTwoEarlierCutoffs ⟨D, h⟩ true hD5
    change triplingUpperEvenHelperThreshold (D - 3 + true.toNat) D ≤ 52 at hb
    rw [hd] at hb
    exact (not_lt_of_ge hb) hshort
  · have hd : D - 3 + false.toNat = d := by simp; omega
    have hb := fiftyTwoEarlierCutoffs ⟨D, h⟩ false hD5
    change triplingUpperEvenHelperThreshold (D - 3 + false.toNat) D ≤ 52 at hb
    rw [hd] at hb
    exact (not_lt_of_ge hb) hshort

#print axioms triplingUpperHalving_lift_afterPositive
#print axioms triplingClock52_lowPositivePhase
#print axioms triplingClockFiftyTwoShallowLanding
#print axioms triplingAgreement_of_clockFiftyTwoShallow
#print axioms triplingClockFiftyTwoShallowPhaseLo_of_short

end CollatzConjecture
