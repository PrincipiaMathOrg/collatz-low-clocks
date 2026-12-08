import Collatz.Ledger.TriplingLowSecondaryShortClosure
import Collatz.Ledger.TriplingLowSecondaryWidthOneRetimed

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1600000

private theorem widthOneRetimedClosure_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Any allocation of the binary and ternary precision works when both actual
helper weights are strictly smaller than the original parent weight. -/
theorem triplingAgreement_of_lowSecondaryWidthOneRetimedAtPrices {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b w a m p r : ℕ}
    (hp2 : 2 ≤ p) (hindex : a + m = p + 6) (hshape : w + 1 = 2 ^ a * (3 ^ m * r))
    (hA : W (2048 * 3 ^ (p + 2) * r - 26) < W b)
    (hB : W (16384 * 3 ^ p * r - 26) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 2 * w) ↔ P w := by
  have hr : 0 < r := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hshape
  have hphase := triplingNegativePhase_adjacentRetimedOfPrices hp hp2 hr hA hB hbelow
  have hl := adaptive_odd_shift (a + 1) (3 ^ m * r) (by positivity)
  have hh := adaptive_odd_shift a (3 ^ m * r) (by positivity)
  rw [show 2 ^ (a + 1) * (3 ^ m * r) - 1 = 1 + 2 * w by rw [pow_succ', mul_assoc]; omega,
    ← mul_assoc, ← pow_add, show a + 1 + m = p + 7 by omega] at hl
  rw [show 2 ^ a * (3 ^ m * r) - 1 = w by omega, ← mul_assoc, ← pow_add, hindex] at hh
  exact (widthOneRetimedClosure_label hp hl).trans (hphase.symm.trans (widthOneRetimedClosure_label hp hh).symm)

/-- A checked effective-width-one replay followed by a strictly priced retimed
return, with no restriction to a list of selected depth or phase rows. -/
def TriplingLowSecondaryWidthOneRetimedCoveredWith (W : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ d δ g s u v w a m p r : ℕ, d < 40 ∧ δ < 2 ∧ 2 ≤ g ∧ g ≤ 4 ∧ b = 2 ^ d * u ∧
    Odd v ∧ Odd w ∧ 3 ^ (d + 2 + δ) * u = 1 + 2 ^ g * v ∧ 3 * v + 1 = 2 ^ (s + 1) * w ∧
    (triplingLowSecondaryProfile d δ g).clock ≤ s + g + 1 ∧
    (triplingLowSecondaryProfile d δ g).length g s = 1 ∧ 2 ≤ p ∧ a + m = p + 6 ∧
    w + 1 = 2 ^ a * (3 ^ m * r) ∧ W (2048 * 3 ^ (p + 2) * r - 26) < W b ∧
    W (16384 * 3 ^ p * r - 26) < W b

theorem triplingAgreement_of_lowSecondaryWidthOneRetimedCoveredWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (hb : TriplingLowSecondaryWidthOneRetimedCoveredWith W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, δ, g, s, u, v, w, a, m, p, r, hd, hδ, hg, hg', rfl, hv, _, hupper, hsteps,
    hclock, hwidth, hp2, hindex, hshape, hA, hB⟩ := hb
  exact (triplingAgreement_iff_lowClockSecondaryWidthOne hp hd hδ hg hg' hv hupper hsteps hclock hwidth).mpr
    (triplingAgreement_of_lowSecondaryWidthOneRetimedAtPrices hp hp2 hindex hshape hA hB hbelow)

#print axioms triplingAgreement_of_lowSecondaryWidthOneRetimedAtPrices
#print axioms triplingAgreement_of_lowSecondaryWidthOneRetimedCoveredWith

end CollatzConjecture
