import Collatz.Ledger.TriplingLowSecondaryReplay
import Collatz.Ledger.TriplingLowSecondaryWidthOne

namespace CollatzConjecture

open Function

/-- An upper price for the quarter helper can be compared with the lower
price of the original base uniformly over compatible ranks. -/
def TriplingLowSecondaryQuarterFits (b c : ℕ) : Prop :=
  1048576 * c < extendedTriplingWeight b ∨
    (c < extendedTriplingWeight b ∧ extendedTriplingWeight c = c ∧
      (c % 4 ≠ 1 ∨ (3 * c + 1) % 512 = 128) ∧ c % 262144 ≠ 194543)

theorem triplingLowSecondaryQuarterFits_price {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b c : ℕ} (h : TriplingLowSecondaryQuarterFits b c) : W c < W b := by
  rcases h with hcap | ⟨hsize, hunit, hbinary, hreserve⟩
  · exact (hW.2.1 c).trans_lt (hcap.trans_le (hW.1 b))
  · exact (hW.2.2 c hunit hbinary hreserve).trans_lt (hsize.trans_le (hW.1 b))

/-- The signed reference isolates the same width-one positive comparison
at every certified low-clock profile with enough precision for its replay. -/
theorem triplingAgreement_iff_lowClockSecondaryWidthOne {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    {d δ g s u v w : ℕ} (hd : d < 40) (hδ : δ < 2) (hg : 2 ≤ g) (hg' : g ≤ 4)
    (hv : Odd v) (hupper : 3 ^ (d + 2 + δ) * u = 1 + 2 ^ g * v)
    (hsteps : 3 * v + 1 = 2 ^ (s + 1) * w)
    (hclock : (triplingLowSecondaryProfile d δ g).clock ≤ s + g + 1)
    (hwidth : (triplingLowSecondaryProfile d δ g).length g s = 1) :
    (P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1)) ↔ (P (1 + 2 * w) ↔ P w) := by
  let r := triplingLowSecondaryProfile d δ g
  obtain ⟨hleft, hright⟩ :=
    triplingLowSecondaryProfile_labelLandings hp hd hδ hg hg' hv hupper hsteps hclock
  change s + g + 1 - r.clock + 2 * r.excess = 1 at hwidth
  have he : r.excess = 0 := by omega
  have hn : s + g + 1 - r.clock = 1 := by omega
  change P (2 ^ d * u) ↔ P (1 + 2 ^ (s + g + 1 - r.clock) * (3 ^ r.excess * w)) at hleft
  rw [he, hn, pow_zero, pow_one, one_mul] at hleft
  exact iff_congr hleft hright

def TriplingLowSecondaryWidthOneCovered (b : ℕ) : Prop :=
  ∃ d δ g s u v w h t : ℕ, d < 40 ∧ δ < 2 ∧ 2 ≤ g ∧ g ≤ 4 ∧ b = 2 ^ d * u ∧
    Odd v ∧ Odd w ∧ 3 ^ (d + 2 + δ) * u = 1 + 2 ^ g * v ∧ 3 * v + 1 = 2 ^ (s + 1) * w ∧
    (triplingLowSecondaryProfile d δ g).clock ≤ s + g + 1 ∧
    (triplingLowSecondaryProfile d δ g).length g s = 1 ∧ 1 ≤ h ∧ Odd t ∧ w = 2 ^ h * t - 1 ∧
    ((3 ^ h * t) % 4 = 3 ∨
      ((3 ^ h * t) % 32 = 9 ∧ TriplingLowSecondaryQuarterFits b ((3 * (3 ^ h * t) + 5) / 32)))

theorem triplingAgreement_of_lowSecondaryWidthOneCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingLowSecondaryWidthOneCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, δ, g, s, u, v, w, h, t, hd, hδ, hg, hg', rfl, hv, _, hupper, hsteps,
    hclock, hwidth, hh, ht, hw, hclose⟩ := h
  apply (triplingAgreement_iff_lowClockSecondaryWidthOne hp hd hδ hg hg' hv hupper hsteps hclock hwidth).mpr
  rcases hclose with hfree | ⟨hphase, hprice⟩
  · exact triplingAgreement_of_lowSecondaryWidthOneOddExit hp hh ht hw hfree
  · exact triplingAgreement_of_lowSecondaryWidthOneQuarter hp hh ht hw hphase
      (triplingLowSecondaryQuarterFits_price hW hprice) hbelow

#print axioms triplingLowSecondaryQuarterFits_price
#print axioms triplingAgreement_iff_lowClockSecondaryWidthOne
#print axioms triplingAgreement_of_lowSecondaryWidthOneCovered

end CollatzConjecture
