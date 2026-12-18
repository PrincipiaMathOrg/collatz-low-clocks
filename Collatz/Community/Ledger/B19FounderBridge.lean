import Mathlib
import Collatz.Community.Ledger.B19KeepInclusion
import Collatz.Community.Ledger.B19Extraction

/-!
# Joint B19 founder bridge (stage 9 prep, do not submit
until B19KeepInclusion + B19Extraction land)

Extraction gives, from `Mark extra b`, a witness `h` with
`h % 8 = 7`, `Keep (82 + 288 * h)` (the
`TwoFamilyIndependentPointed.Keep` abbrev, definitionally
`StratifiedPrice.Keep LowDonors Donors`), and a selected
contact whose claim value is `82 + 288 * h`.
Keep inclusion gives `ten_no_hit_keep`: no non-survivor
founder form hits a Keep point.  Hence the extracted
founder `82 + 288 * h` is not on any non-survivor founder
form.  This is the assembly step occurrence completeness
feeds: once the Used path is shown to be one of the 11
direct occurrences, the founder form is one of the 11,
the ten non-survivors are excluded here, and only the
2526 survivor remains for the margin/clock stage.

Not proved: occurrence completeness, survivor margin,
exclusion, MarkedRows i=18.
-/

namespace CollatzConjecture.B19FounderBridge

open CollatzConjecture.B19OccurrenceForms

/-- The extracted founder is not on a non-survivor form. -/
theorem founder_not_nonSurvivor_of_mark
    {extra : ℕ → Prop} {b : ℕ}
    (mark : CollatzConjecture.Row314NestedSiblingRule.Mark
      extra b) :
    ∃ h, CollatzConjecture.Row314CommonRank.Guard h ∧
      CollatzConjecture.Row314NestedSiblingRule.Base extra h ∧
      h % 8 = 7 ∧
      (∀ AM ∈ nonSurvivorFounders, ∀ u : ℤ,
        AM.1 + AM.2 * u ≠ ((82 + 288 * h : ℕ) : ℤ)) ∧
      ∃ z, CollatzConjecture.Row314CompFiveLocate.pick (h / 8)
          = some z ∧
        CollatzConjecture.Row314CompFiveGraph.Used
          z.index z.parameter b ∧
        CollatzConjecture.Row314CompFiveData.header z.index
          = some z.claim ∧
        CollatzConjecture.ThreeHeightSixGateCertificates.value
          z.claim.form z.parameter = 82 + 288 * h := by
  obtain ⟨h, gd, res, phase, keep, z, pick, used, header,
    value⟩ := CollatzConjecture.B19Extraction.extraction mark
  refine ⟨h, gd, res, phase, ?_, z, pick, used, header, value⟩
  intro AM hAM u
  exact CollatzConjecture.B19KeepInclusion.ten_no_hit_keep
    hAM keep u

#print axioms founder_not_nonSurvivor_of_mark

end CollatzConjecture.B19FounderBridge
