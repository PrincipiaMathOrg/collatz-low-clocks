import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Ledger.TriplingClockTwentyFivePhaseFortyTwoR3
import Collatz.Ledger.TriplingPositiveTailLowGap

namespace CollatzConjecture

open Function

set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

private theorem lowSecondaryWidthOne_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The two width-one labels reach neighboring minus-one lifts along the same odd run. -/
theorem triplingLowSecondaryWidthOne_oddExit {h t w : ℕ} (hh : 1 ≤ h) (ht : Odd t)
    (hw : w = 2 ^ h * t - 1) :
    shortcutStep^[h + 1] (1 + 2 * w) = 3 * (3 ^ h * t) - 1 ∧
      shortcutStep^[h] w = 3 ^ h * t - 1 := by
  have hpow : 2 ≤ (2 : ℕ) ^ h := by
    change 2 ^ 1 ≤ 2 ^ h
    exact Nat.pow_le_pow_right (by decide) hh
  have hsize : 2 ≤ 2 ^ h * t := hpow.trans (Nat.le_mul_of_pos_right _ ht.pos)
  have hx : shortcutStep (1 + 2 * w) = 3 * w + 2 := by
    have ho : Odd (1 + 2 * w) := ⟨w, by omega⟩
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    omega
  have hX : 3 * w + 2 = 2 ^ h * (3 * t) - 1 := by
    rw [show 2 ^ h * (3 * t) = 3 * (2 ^ h * t) by ring]
    omega
  constructor
  · rw [iterate_succ_apply, hx, hX]
    have he := adaptive_odd_shift h (3 * t) (Nat.mul_pos (by decide) ht.pos)
    rw [show 3 ^ h * (3 * t) = 3 * (3 ^ h * t) by ring] at he
    exact he
  · rw [hw]
    exact adaptive_odd_shift h t ht.pos

/-- The phase-three odd exit gives an ordinary merger for width one. -/
theorem triplingAgreement_of_lowSecondaryWidthOneOddExit {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {h t w : ℕ} (hh : 1 ≤ h) (ht : Odd t)
    (hw : w = 2 ^ h * t - 1) (hphase : (3 ^ h * t) % 4 = 3) :
    P (1 + 2 * w) ↔ P w := by
  let q := 3 ^ h * t
  let j := q / 4
  have hq : q = 3 + 4 * j := by change q % 4 = 3 at hphase; omega
  obtain ⟨hl, hr⟩ := triplingLowSecondaryWidthOne_oddExit hh ht hw
  have hL : shortcutStep^[2] (3 * q - 1) = 2 + 3 * j := by
    rw [show 3 * q - 1 = 8 + 2 ^ 2 * (3 * j) by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 8 = 2 by decide, show shortcutSlope 2 8 = 1 by decide, one_mul]
  have hR : shortcutStep^[2] (q - 1) = 2 + 3 * j := by
    rw [show q - 1 = 2 + 2 ^ 2 * j by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 2 = 2 by decide, show shortcutSlope 2 2 = 3 by decide]
  exact (lowSecondaryWidthOne_label hp hl).trans ((lowSecondaryWidthOne_label hp hL).trans
    ((lowSecondaryWidthOne_label hp hR).symm.trans (lowSecondaryWidthOne_label hp hr).symm))

/-- The other odd exit reduces width one to the exact gap-two comparison. -/
theorem triplingAgreement_iff_lowSecondaryWidthOneGapTwo {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {h t w : ℕ} (hh : 1 ≤ h) (ht : Odd t)
    (hw : w = 2 ^ h * t - 1) (hphase : (3 ^ h * t) % 4 = 1) :
    (P (1 + 2 * w) ↔ P w) ↔
      (P ((3 ^ h * t - 1) / 4) ↔ P (9 * ((3 ^ h * t - 1) / 4) + 2)) := by
  let q := 3 ^ h * t
  let z := (q - 1) / 4
  have hq : q = 1 + 4 * z := by change q % 4 = 1 at hphase; dsimp only [z]; omega
  obtain ⟨hl, hr⟩ := triplingLowSecondaryWidthOne_oddExit hh ht hw
  have hL : shortcutStep^[2] (3 * q - 1) = 9 * z + 2 := by
    rw [show 3 * q - 1 = 2 + 2 ^ 2 * (3 * z) by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 2 = 2 by decide, show shortcutSlope 2 2 = 3 by decide]
    ring
  have hR : shortcutStep^[2] (q - 1) = z := by
    rw [show q - 1 = 2 ^ 2 * z by omega]
    exact shortcutFork_halvings 2 z
  have hLeft := (lowSecondaryWidthOne_label hp hl).trans (lowSecondaryWidthOne_label hp hL)
  have hRight := (lowSecondaryWidthOne_label hp hr).trans (lowSecondaryWidthOne_label hp hR)
  exact ⟨fun h => hRight.symm.trans (h.symm.trans hLeft),
    fun h => hLeft.trans (h.symm.trans hRight.symm)⟩

/-- When the odd exit is nine modulo thirty-two, the gap-two quarter is admissible.
An exact strict price for that single helper closes the width-one pair. -/
theorem triplingAgreement_of_lowSecondaryWidthOneQuarter {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b h t w : ℕ} (hh : 1 ≤ h) (ht : Odd t)
    (hw : w = 2 ^ h * t - 1) (hphase : (3 ^ h * t) % 32 = 9)
    (hprice : W ((3 * (3 ^ h * t) + 5) / 32) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (1 + 2 * w) ↔ P w := by
  let q := 3 ^ h * t
  let j := q / 32
  let z := (q - 1) / 4
  let c := (3 * q + 5) / 32
  change q % 32 = 9 at hphase
  have hq : q = 9 + 32 * j := by omega
  have hz : z = 2 + 8 * j := by dsimp only [z]; omega
  have hc : c = 1 + 3 * j := by dsimp only [c]; omega
  have hco : (3 : ℕ) ∣ q := (pow_dvd_pow 3 hh).trans (dvd_mul_right _ _)
  have hq3 := Nat.mod_eq_zero_of_dvd hco
  have hj : j % 3 = 0 := by omega
  have hmod : c % 9 = 1 := by rw [hc]; omega
  have hz8 : z % 8 = 2 := by omega
  have hcs : 3 * z + 2 = 8 * c := by rw [hz, hc]; ring
  have hphase4 : q % 4 = 1 := by
    rw [← Nat.mod_mod_of_dvd q (by decide : 4 ∣ 32), hphase]
  apply (triplingAgreement_iff_lowSecondaryWidthOneGapTwo hp hh ht hw hphase4).mpr
  apply (triplingGapTwo_iff_evenQuarter hp hz8 hcs).mpr
  exact hbelow c (by omega) hmod hprice

/-- A protected quarter is affordable as soon as the guard checks its raw size. -/
theorem triplingAgreement_of_lowSecondaryWidthOneProtectedQuarter {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h t w : ℕ} (hh : 1 ≤ h) (ht : Odd t) (hw : w = 2 ^ h * t - 1)
    (hphase : (3 ^ h * t) % 32 = 9)
    (h1 : ((3 * (3 ^ h * t) + 5) / 32) % 81 ≠ 1)
    (h17 : ((3 * (3 ^ h * t) + 5) / 32) % 81 ≠ 64)
    (hprotected : TriplingClockTwentyFiveReverseEntryProtected ((3 * (3 ^ h * t) + 5) / 32))
    (hraw : (3 * (3 ^ h * t) + 5) / 32 < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (1 + 2 * w) ↔ P w := by
  have he := triplingClockTwentyFiveReverseEntry_weight hW h1 h17 hprotected
  apply triplingAgreement_of_lowSecondaryWidthOneQuarter hp hh ht hw hphase ?_ hbelow
  rw [he]
  exact hraw.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))

#print axioms triplingLowSecondaryWidthOne_oddExit
#print axioms triplingAgreement_of_lowSecondaryWidthOneOddExit
#print axioms triplingAgreement_iff_lowSecondaryWidthOneGapTwo
#print axioms triplingAgreement_of_lowSecondaryWidthOneQuarter
#print axioms triplingAgreement_of_lowSecondaryWidthOneProtectedQuarter

end CollatzConjecture
