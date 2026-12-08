import Collatz.Ledger.TriplingLowSecondaryShortClosure
import Collatz.Ledger.TriplingLowSecondaryWidthOneFunded
import Collatz.Ledger.TriplingLowSecondaryWidthOneSmallMixer
import Collatz.Ledger.TriplingLowSecondaryWidthOneTotalEight
import Collatz.Ledger.TriplingLowSecondaryWidthOneRetimedClosure
import Collatz.Ledger.TriplingLowSecondaryWidthOneStablePrefix
import Collatz.Ledger.TriplingLowSecondaryEvenGapRestart

namespace CollatzConjecture

/-- The uniform price for a long odd run can be checked at any width-one
entry. The entry need only supply this price and the certified landings. -/
def TriplingLowSecondaryWidthOneFundedCoveredWith (price : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ d δ g s u v w h t : ℕ, d < 40 ∧ δ < 2 ∧ 2 ≤ g ∧ g ≤ 4 ∧ b = 2 ^ d * u ∧
    Odd v ∧ 3 ^ (d + 2 + δ) * u = 1 + 2 ^ g * v ∧ 3 * v + 1 = 2 ^ (s + 1) * w ∧
    (triplingLowSecondaryProfile d δ g).clock ≤ s + g + 1 ∧
    (triplingLowSecondaryProfile d δ g).length g s = 1 ∧
    10 ≤ h ∧ Odd t ∧ w = 2 ^ h * t - 1 ∧ 1458 * (w + 1) - 26 < price b

theorem triplingAgreement_of_lowSecondaryWidthOneFundedCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {price : ℕ → ℕ} {b : ℕ} (hbudget : price b ≤ W b)
    (h : TriplingLowSecondaryWidthOneFundedCoveredWith price b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, δ, g, s, u, v, w, h, t, hd, hδ, hg, hg', rfl, hv, hupper, hsteps,
    hclock, hwidth, hh, ht, hw, hprice⟩ := h
  apply (triplingAgreement_iff_lowClockSecondaryWidthOne hp hd hδ hg hg' hv hupper hsteps hclock hwidth).mpr
  exact triplingAgreement_of_lowSecondaryWidthOneFundedRun hp hW hh ht hw (hprice.trans_le hbudget) hbelow

def TriplingLowSecondaryWidthOnePaidCoveredWith (price : ℕ → ℕ) (b : ℕ) : Prop :=
  TriplingLowSecondaryWidthOneFundedCoveredWith price b ∨
    ((b % 9216 = 3241 ∨ b % 18432 = 7849 ∨ b % 18432 = 17065 ∨ b % 147456 = 138349) ∧
      1048576 * b ≤ price b)

theorem triplingAgreement_of_lowSecondaryWidthOnePaidCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {price : ℕ → ℕ} {b : ℕ} (hbudget : price b ≤ W b)
    (h : TriplingLowSecondaryWidthOnePaidCoveredWith price b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  rcases h with h | ⟨hguard, hcharge⟩
  · exact triplingAgreement_of_lowSecondaryWidthOneFundedCovered hp hW hbudget h hbelow
  · rcases hguard with hfour | hfive | hsix | hseven
    · exact triplingAgreement_of_clockFourPhaseTwoH1DepthFourOrFive hp hW (Or.inl hfour)
        (hcharge.trans hbudget) hbelow
    · exact triplingAgreement_of_clockFourPhaseTwoH1DepthFourOrFive hp hW (Or.inr hfive)
        (hcharge.trans hbudget) hbelow
    · exact triplingAgreement_of_clockFourPhaseTwoH1DepthSix hp hW hsix (hcharge.trans hbudget) hbelow
    · exact triplingAgreement_of_clockTwoPhaseTwoH1DepthSeven hp hW hseven (hcharge.trans hbudget) hbelow

def TriplingLowSecondaryWidthOneStablePrefixCovered (b : ℕ) : Prop :=
  ∃ d δ g s u v w h t : ℕ, d < 40 ∧ δ < 2 ∧ 2 ≤ g ∧ g ≤ 4 ∧ b = 2 ^ d * u ∧
    Odd v ∧ 3 ^ (d + 2 + δ) * u = 1 + 2 ^ g * v ∧ 3 * v + 1 = 2 ^ (s + 1) * w ∧
    (triplingLowSecondaryProfile d δ g).clock ≤ s + g + 1 ∧
    (triplingLowSecondaryProfile d δ g).length g s = 1 ∧ 4 ≤ b ∧ w ≤ 6 * b ∧
    1 ≤ h ∧ h ≤ 3 ∧ Odd t ∧ w = 2 ^ h * t - 1 ∧ 2 ^ 24 ∣ 5 * (3 ^ h * t) - 1

theorem triplingAgreement_of_lowSecondaryWidthOneStablePrefixCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingLowSecondaryWidthOneStablePrefixCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, δ, g, s, u, v, w, h, t, hd, hδ, hg, hg', rfl, hv, hupper, hsteps,
    hclock, hwidth, hb, hwb, hh, hh', ht, hw, hbits⟩ := h
  exact triplingAgreement_of_lowClockSecondaryWidthOneStablePrefix hp hW hd hδ hg hg' hv hupper hsteps
    hclock hwidth hb hwb hh hh' ht hw hbits hbelow

def TriplingLowSecondaryWidthOneDispatchCovered (b : ℕ) : Prop :=
  TriplingLowSecondaryWidthOneCovered b ∨ TriplingLowSecondaryWidthOnePaidCoveredWith extendedTriplingWeight b ∨
    TriplingLowSecondaryWidthOneStablePrefixCovered b ∨ TriplingLowSecondaryWidthOneEvenGapRestartCovered b

theorem triplingAgreement_of_lowSecondaryWidthOneDispatchCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingLowSecondaryWidthOneDispatchCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  rcases h with h | h | h | h
  · exact triplingAgreement_of_lowSecondaryWidthOneCovered hp hW h hbelow
  · exact triplingAgreement_of_lowSecondaryWidthOnePaidCovered hp hW (hW.1 b) h hbelow
  · exact triplingAgreement_of_lowSecondaryWidthOneStablePrefixCovered hp hW h hbelow
  · exact triplingAgreement_of_lowSecondaryWidthOneEvenGapRestartCovered hp hW h hbelow

def TriplingLowSecondaryWidthOneRankCovered (W : ℕ → ℕ) (b : ℕ) : Prop :=
  TriplingLowSecondaryWidthOnePaidCoveredWith W b ∨ TriplingLowSecondaryWidthOneRetimedCoveredWith W b

theorem triplingAgreement_of_lowSecondaryWidthOneRankCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingLowSecondaryWidthOneRankCovered W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  rcases h with h | h
  · exact triplingAgreement_of_lowSecondaryWidthOnePaidCovered hp hW le_rfl h hbelow
  · exact triplingAgreement_of_lowSecondaryWidthOneRetimedCoveredWith hp h hbelow

#print axioms triplingAgreement_of_lowSecondaryWidthOneFundedCovered
#print axioms triplingAgreement_of_lowSecondaryWidthOnePaidCovered
#print axioms triplingAgreement_of_lowSecondaryWidthOneStablePrefixCovered
#print axioms triplingAgreement_of_lowSecondaryWidthOneDispatchCovered
#print axioms triplingAgreement_of_lowSecondaryWidthOneRankCovered

end CollatzConjecture
