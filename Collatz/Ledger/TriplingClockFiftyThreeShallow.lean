import Collatz.Ledger.TriplingClockFiftySixShallow
import Collatz.Ledger.TriplingClockFiftyNineReturn
import Collatz.Ledger.TriplingUpperEvenHelper

namespace CollatzConjecture

open Function

set_option maxRecDepth 15000
set_option maxHeartbeats 350000

private theorem clock53LowPositiveChecked :
    earlySignedCheck ⟨2 ^ 24 * 403, 2 ^ 24 * 1458⟩ ⟨3627, 13122⟩
      0 (11, 1) ⟨1209, 4374⟩ [⟨412695, 11, 0, 4, false, 1, 11, true⟩] = true := by
  decide

/-- An affordable comparison between (3v) and (9v) supplies the lower
positive phase using the odd-unit ninefold comparison. -/
theorem triplingClock53_lowPositivePhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 1458 = 403) (hraw : 2 ^ 33 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (1 + 9 * v) := by
  let j := v / 1458
  have hv : v = 403 + 1458 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hcost : (⟨2 ^ 24 * 403, 2 ^ 24 * 1458⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 24 * 403 + (2 ^ 24 * 1458) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact (Nat.mul_le_mul_right v (by decide : (2 : ℕ) ^ 24 ≤ 2 ^ 33)).trans hraw
  have hcmp := earlySignedCheck_sound hp hW clock53LowPositiveChecked j hcost hbelow
  change P (1209 + 4374 * j) ↔ P (3627 + 13122 * j) at hcmp
  have h3v : 3 * v = 1209 + 4374 * j := by rw [hv]; ring
  have h9v : 9 * v = 3627 + 13122 * j := by rw [hv]; ring
  rw [← h3v, ← h9v] at hcmp
  have ho : Odd v := Nat.odd_iff.mpr (by rw [← Nat.mod_mod_of_dvd v (by decide : 2 ∣ 1458), hres])
  have hunit : v % 3 ≠ 0 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 1458), hres]
    decide
  have hnine := triplingOddNine_of_unitWithBudget hp hW ho hunit hraw hbelow
  have hlanding := triplingRationalBridgePhase hp (n := 0) (E := 2) (i := 1) ho (by decide)
  have hland : P (1 + 9 * v) ↔ P (3 * v) := by
    simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true, pow_one,
      show (3 : ℕ) ^ 2 = 9 by decide] using hlanding
  exact hnine.symm.trans (hcmp.symm.trans hland.symm)

/-- Each coefficient funds the last positive-phase edge and OddNine.
The phase-14 coefficient uses the available budget between two powers of two. -/
def triplingClockFiftyThreeShallowPrice (D : ℕ) : ℕ :=
  if D = 13 then 2 ^ 41 else if D = 14 then 3 * 2 ^ 40 else
    if D = 16 ∨ D = 17 then 2 ^ 36 else if D = 18 then 2 ^ 38 else
    if D = 19 then 2 ^ 37 else 2 ^ 33

private structure FiftyThreeShallowRow (D : ℕ) where
  offset : ℕ
  exponent : ℕ
  offsetCases : offset = 1 ∨ offset = 2
  phase :
    (4 ≤ triplingPositiveLandingPhaseIndex offset exponent ∧
      1048576 * triplingPositiveSmallPhaseBase 1
        (triplingPositiveLandingPhaseIndex offset exponent - 1) <
          triplingClockFiftyThreeShallowPrice D) ∨ (offset = 1 ∧ exponent = 2)
  destination :
    (shortcutRationalNumeratorStep ((3 : ℤ) ^ D))^[53] 1 = 3 ^ D * (offset : ℤ)
  odds : shortcutRationalOddCount ((3 : ℤ) ^ D) 53 1 = D + exponent

private theorem fiftyThreeShallowRow {D : ℕ} (hlo : 13 ≤ D) (hhi : D ≤ 25) :
    Nonempty (FiftyThreeShallowRow D) := by
  interval_cases D
  · exact ⟨⟨1, 13, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨2, 14, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 8, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 10, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 10, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 11, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨2, 11, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 2, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 2, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨2, 7, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 3, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 3, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 2, by decide, by decide, by decide, by decide⟩⟩

private theorem fiftyThreeShallowPrice {d D u v : ℕ} (hDlo : 13 ≤ D) (hDhi : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 53 * v) :
    triplingClockFiftyThreeShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed : 3 ^ D * triplingClockFiftyThreeShallowPrice D ≤ 2 ^ (D + 50) := by
    interval_cases D <;> decide
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D + 50 ≤ d + 53))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 53) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem fiftyThreeShallowLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {clock x y : ℕ} (h : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Every shallow positive reference that can exceed the earlier cutoff
returns at clock 53. -/
theorem triplingAgreement_of_clockFiftyThreeShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 13 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 53 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 53 * v by positivity)) hshape
  have hres : v % 1458 = 403 :=
    triplingUpperCofactorResidue (m := 6) (r := 403) (by omega) (by decide) hshape hv (by decide)
  have hunit : v % 3 ≠ 0 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 1458), hres]
    decide
  obtain ⟨row⟩ := fiftyThreeShallowRow hDlo hDhi
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (53 + 0 : ℕ) * (v : ℤ) := by
    exact_mod_cast hshape
  have hlanding : shortcutStep^[53] u = row.offset + 3 ^ row.exponent * v := by
    simpa only [pow_zero, one_mul] using
      (triplingRationalReplay_scaled (m := D) (k := 0) (g := 53) (E := row.exponent)
        (A := row.offset) (by omega) hx (by simpa only [Nat.sub_zero] using row.destination)
        (by simpa only [Nat.sub_zero] using row.odds))
  have hmin : 2 ^ 33 ≤ triplingClockFiftyThreeShallowPrice D := by
    unfold triplingClockFiftyThreeShallowPrice
    split_ifs <;> decide
  have hbudget := fiftyThreeShallowPrice hDlo hDhi hphase hshape
  have hcore : P v ↔ P (row.offset + 3 ^ row.exponent * v) := by
    rcases row.phase with ⟨hindex, hcoefficient⟩ | ⟨hoffset, hexponent⟩
    · exact triplingAgreement_of_pricedPositiveLanding hp hW hv hunit row.offsetCases hindex
        hmin hcoefficient hbudget hbelow
    · rw [hoffset, hexponent, show (3 : ℕ) ^ 2 = 9 by decide]
      exact triplingClock53_lowPositivePhase hp hW hres
        ((Nat.mul_le_mul_right v hmin).trans hbudget) hbelow
  have hlow := (fiftyThreeShallowLabel hp (shortcutFork_halvings d u)).trans
    (fiftyThreeShallowLabel hp hlanding)
  have hhigh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 53) hphase hshape
  exact hlow.trans (hcore.symm.trans hhigh.symm)

private theorem fiftyThreeEarlierCutoffs : ∀ D : Fin 13, ∀ phase : Bool, 5 ≤ D.val →
    triplingUpperEvenHelperThreshold (D.val - 3 + phase.toNat) D.val ≤ 53 := by
  decide

/-- The earlier even helper covers the smaller shallow phase profiles. -/
theorem triplingClockFiftyThreeShallowPhaseLo_of_short {d D : ℕ}
    (hD5 : 5 ≤ D) (hphase : D = d + 2 ∨ D = d + 3)
    (hshort : 53 < triplingUpperEvenHelperThreshold d D) : 13 ≤ D := by
  by_contra! h
  rcases hphase with hphase | hphase
  · have hd : D - 3 + true.toNat = d := by simp; omega
    have hb := fiftyThreeEarlierCutoffs ⟨D, h⟩ true hD5
    change triplingUpperEvenHelperThreshold (D - 3 + true.toNat) D ≤ 53 at hb
    rw [hd] at hb
    exact (not_lt_of_ge hb) hshort
  · have hd : D - 3 + false.toNat = d := by simp; omega
    have hb := fiftyThreeEarlierCutoffs ⟨D, h⟩ false hD5
    change triplingUpperEvenHelperThreshold (D - 3 + false.toNat) D ≤ 53 at hb
    rw [hd] at hb
    exact (not_lt_of_ge hb) hshort

#print axioms triplingClock53_lowPositivePhase
#print axioms triplingAgreement_of_clockFiftyThreeShallow
#print axioms triplingClockFiftyThreeShallowPhaseLo_of_short

end CollatzConjecture
