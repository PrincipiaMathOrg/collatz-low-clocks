import Collatz.Community.Ledger.TriplingTiedSixSurvey
import Collatz.Community.Ledger.TriplingWidthSixHeightFortyEight

/-! # Tied width six: every long reset at heights `40 ≤ h ≤ 1504` except four

`TriplingTiedUniformInterval.surveyedAgreement` covers `40 ≤ h ≤ 1504` outside
`{48, 57, 59, 66, 72}`; `TriplingWidthSixHeightFortyEight.agreement` covers `h = 48`
through the smaller helper `c = (3^32 v - 5)/4`. The heights `57, 59, 66, 72` remain:
there the upper arm reaches `3^e S - 1` (`e = 141, 149, 164`) or `3^121 S - 7` with
`S = 2^(k-3h) s` free, and no determined helper or interval edge meets its orbit. -/

namespace CollatzConjecture.TriplingTiedSixHeights

theorem agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {t h v k s : ℕ} (lo : 40 ≤ h) (hi : h ≤ 1504)
    (good : h ∉ [57, 59, 66, 72]) (shape : 2+18*t=2^h*v)
    (reset : 3^h*v=1+2^k*s) (odd : Odd s) (long : 3*h≤k)
    (below : TriplingAgreementBelowWith W P (3+64*t)) :
    P (3+64*t) ↔ P (9*(3+64*t)-1) := by
  by_cases h48 : h = 48
  · subst h48
    exact TriplingWidthSixHeightFortyEight.agreement hp hw t v k s shape reset odd
      (by omega) below
  · apply TriplingTiedUniformInterval.surveyedAgreement hp hw lo hi _ shape reset odd long below
    simp only [List.mem_cons, List.not_mem_nil, or_false] at good ⊢
    omega

end CollatzConjecture.TriplingTiedSixHeights

#print axioms CollatzConjecture.TriplingTiedSixHeights.agreement
