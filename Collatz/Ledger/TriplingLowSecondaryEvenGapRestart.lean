import Collatz.Ledger.TriplingLowSecondaryShortClosure
import Collatz.Ledger.TriplingContractingStableTail

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1800000

private theorem evenGapRestart_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The two six-step words change the offset from two to minus one. -/
theorem triplingAgreement_iff_evenGapRestart {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {Z : ℕ} (hz : Z % 64 = 40) :
    (P Z ↔ P (9 * Z + 2)) ↔ (P ((3 * Z + 8) / 64) ↔ P (9 * ((3 * Z + 8) / 64) - 1)) := by
  let j := Z / 64
  have hform : Z = 40 + 64 * j := by dsimp [j]; omega
  have hx : (3 * Z + 8) / 64 = 2 + 3 * j := by clear * - hform; omega
  have hL : shortcutStep^[6] Z = 2 + 3 * j := by
    rw [show Z = 40 + 2 ^ 6 * j by exact hform, shortcutIterate_add_pow,
      show shortcutStep^[6] 40 = 2 by decide, show shortcutSlope 6 40 = 3 by decide]
  have hR : shortcutStep^[6] (9 * Z + 2) = 9 * (2 + 3 * j) - 1 := by
    rw [show 9 * Z + 2 = 362 + 2 ^ 6 * (9 * j) by clear * - hform; omega,
      shortcutIterate_add_pow, show shortcutStep^[6] 362 = 17 by decide,
      show shortcutSlope 6 362 = 3 by decide]
    omega
  rw [hx]
  exact iff_congr (evenGapRestart_label hp hL) (evenGapRestart_label hp hR)

/-- A long lift of the even gap uses the existing all-terminal contracting
return after the ordinary change of coordinate. -/
theorem triplingAgreement_of_evenGapRestart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b Z : ℕ} (hzpos : 2 ≤ Z) (hbits : 2 ^ 30 ∣ 5 * Z - 8)
    (hbudget : (3 * Z + 8) / 64 ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P Z ↔ P (9 * Z + 2) := by
  have h64 : 64 ∣ 5 * Z - 8 := (show 64 ∣ 2 ^ 30 from Nat.pow_dvd_pow 2 (by decide : 6 ≤ 30)).trans hbits
  have hz : Z % 64 = 40 := by clear * - hzpos h64; omega
  let x := (3 * Z + 8) / 64
  have hform : Z = 40 + 64 * (Z / 64) := by clear * - hz; omega
  have hx : x = 2 + 3 * (Z / 64) := by clear * - hform; dsimp only [x]; omega
  have hmetric : 64 * (5 * x - 1) = 3 * (5 * Z - 8) := by clear * - hx hform; omega
  obtain ⟨k, hk⟩ := hbits
  have hprefix : 8 ^ 8 ∣ 5 * x - 1 := by
    refine ⟨3 * k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) ?_⟩
    rw [hmetric, hk, show (2 : ℕ) ^ 30 = 64 * 8 ^ 8 by rfl]
    ring
  have hcovered := triplingContractingStableTailCovered_of_eight (x := x) (b := b)
    (by omega) hbudget (by omega) hprefix
  exact (triplingAgreement_iff_evenGapRestart hp hz).mpr
    (triplingAgreement_of_contractingStableTailCovered hp hW hcovered hbelow)

/-- The short odd run at effective width one reaches the even-gap restart
from the original parent without paying for the entry comparison. -/
theorem triplingAgreement_of_lowSecondaryWidthOneEvenGapRestart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b h t w : ℕ} (hh : 1 ≤ h) (ht : Odd t) (hw : w = 2 ^ h * t - 1)
    (hphase : (3 ^ h * t) % 8 = 1) (hbits : 2 ^ 32 ∣ 5 * (3 ^ h * t) - 37)
    (hbudget : (3 * (3 ^ h * t) + 29) / 256 ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 2 * w) ↔ P w := by
  let q := 3 ^ h * t
  let Z := (q - 1) / 4
  change q % 8 = 1 at hphase
  have hq3 : 3 ∣ q := (pow_dvd_pow 3 hh).trans (dvd_mul_right _ _)
  have hqpos : 0 < q := Nat.mul_pos (by positivity) ht.pos
  have hphase4 : q % 4 = 1 := by clear * - hphase; omega
  have hq : q = 4 * Z + 1 := by clear * - hphase4; dsimp only [Z]; omega
  have hZ : 2 ≤ Z := by clear * - hq3 hqpos hq; omega
  have hscale : 5 * q - 37 = 4 * (5 * Z - 8) := by clear * - hq hZ; omega
  obtain ⟨k, hk⟩ := hbits
  change 5 * q - 37 = 2 ^ 32 * k at hk
  have hprefix : 2 ^ 30 ∣ 5 * Z - 8 := by
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) ?_⟩
    rw [← hscale, hk, ← mul_assoc, show (4 : ℕ) * 2 ^ 30 = 2 ^ 32 by rfl]
  have hxb : (3 * Z + 8) / 64 ≤ b := by
    change (3 * q + 29) / 256 ≤ b at hbudget
    clear * - hq hbudget
    omega
  exact (triplingAgreement_iff_lowSecondaryWidthOneGapTwo hp hh ht hw hphase4).mpr
    (triplingAgreement_of_evenGapRestart hp hW hZ hprefix hxb hbelow)

def TriplingLowSecondaryWidthOneEvenGapRestartCovered (b : ℕ) : Prop :=
  ∃ d δ g s u v w h t : ℕ, d < 40 ∧ δ < 2 ∧ 2 ≤ g ∧ g ≤ 4 ∧ b = 2 ^ d * u ∧
    Odd v ∧ Odd w ∧ 3 ^ (d + 2 + δ) * u = 1 + 2 ^ g * v ∧ 3 * v + 1 = 2 ^ (s + 1) * w ∧
    (triplingLowSecondaryProfile d δ g).clock ≤ s + g + 1 ∧
    (triplingLowSecondaryProfile d δ g).length g s = 1 ∧ 1 ≤ h ∧ Odd t ∧ w = 2 ^ h * t - 1 ∧
    (3 ^ h * t) % 8 = 1 ∧ 2 ^ 32 ∣ 5 * (3 ^ h * t) - 37 ∧ (3 * (3 ^ h * t) + 29) / 256 ≤ b

/-- Every low-clock profile with a funded even-gap restart is removed from the
weighted joint comparison complement. -/
theorem triplingAgreement_of_lowSecondaryWidthOneEvenGapRestartCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb : TriplingLowSecondaryWidthOneEvenGapRestartCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, δ, g, s, u, v, w, h, t, hd, hδ, hg, hg', rfl, hv, _, hupper, hsteps, hclock,
    hwidth, hh, ht, hw, hphase, hbits, hbudget⟩ := hb
  exact (triplingAgreement_iff_lowClockSecondaryWidthOne hp hd hδ hg hg' hv hupper hsteps hclock hwidth).mpr
    (triplingAgreement_of_lowSecondaryWidthOneEvenGapRestart hp hW hh ht hw hphase hbits hbudget hbelow)

#print axioms triplingAgreement_iff_evenGapRestart
#print axioms triplingAgreement_of_evenGapRestart
#print axioms triplingAgreement_of_lowSecondaryWidthOneEvenGapRestart
#print axioms triplingAgreement_of_lowSecondaryWidthOneEvenGapRestartCovered

end CollatzConjecture
