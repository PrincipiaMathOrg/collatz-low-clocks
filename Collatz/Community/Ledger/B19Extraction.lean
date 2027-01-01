import Mathlib
import Collatz.Community.Ledger.Row314MarkedIssuerSparseCut
import Collatz.Community.Ledger.Row314CostedPointed
import Collatz.Community.Ledger.Row314CompFiveLocate
import Collatz.Community.Ledger.Row314CompFiveGraph

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 stage 8 extraction (land2: Mark/Base via
Community MarkedIssuerSparseCut; direct Ledger
NestedSiblingRule import clashed in Community build)

From Mark extra b: a witness h with Guard, Base, h%8=7, whose
founder 82+288h is a physical Keep point (Tight Shield Keep h
with h odd), and a selected contact z with Used z.index
z.parameter b, header z.index = some z.claim, and
value z.claim.form z.parameter = 82+288h. This is the
marked_witness / Tight / terminal / pick_spec extraction of
n-13821c4555, for arbitrary extra (the goal instantiates the
private Extra). Not proved: occurrence completeness (the Used
path is one of 11 direct occurrences, no via arrival),
survivor clocks, exclusion, MarkedRows i=18.
-/

namespace CollatzConjecture.B19Extraction

theorem keep_founder_of_base {extra : ℕ → Prop} {h : ℕ}
    (res : CollatzConjecture.Row314NestedSiblingRule.Base extra h)
    (phase : h % 8 = 7) :
    CollatzConjecture.Row314TwoFamilyIndependentPointed.Keep
      (82 + 288 * h) := by
  rcases res.1 with ⟨even, -⟩ | ⟨-, keep⟩
  · omega
  · exact keep

theorem used_of_terminal {h b : ℕ} (phase : h % 8 = 7)
    (term : CollatzConjecture.Row314CostedPointed.terminal h b) :
    ∃ z, CollatzConjecture.Row314CompFiveLocate.pick (h / 8) = some z ∧
      CollatzConjecture.Row314CompFiveGraph.Used z.index z.parameter b ∧
      CollatzConjecture.Row314CompFiveData.header z.index = some z.claim ∧
      CollatzConjecture.ThreeHeightSixGateCertificates.value
        z.claim.form z.parameter = 82 + 288 * h := by
  obtain ⟨z, picked, used, -⟩ := term
  obtain ⟨z', picked', header, addr, -⟩ :=
    CollatzConjecture.Row314CompFiveLocate.pick_spec (h / 8)
  rw [picked] at picked'
  cases Option.some.inj picked'
  exact ⟨z, picked, used, header, by omega⟩

theorem extraction {extra : ℕ → Prop} {b : ℕ}
    (mark : CollatzConjecture.Row314NestedSiblingRule.Mark extra b) :
    ∃ h, CollatzConjecture.Row314CommonRank.Guard h ∧
      CollatzConjecture.Row314NestedSiblingRule.Base extra h ∧
      h % 8 = 7 ∧
      CollatzConjecture.Row314TwoFamilyIndependentPointed.Keep
        (82 + 288 * h) ∧
      ∃ z, CollatzConjecture.Row314CompFiveLocate.pick (h / 8) = some z ∧
        CollatzConjecture.Row314CompFiveGraph.Used z.index z.parameter b ∧
        CollatzConjecture.Row314CompFiveData.header z.index
          = some z.claim ∧
        CollatzConjecture.ThreeHeightSixGateCertificates.value
          z.claim.form z.parameter = 82 + 288 * h := by
  obtain ⟨-, h, gd, res, phase, term, -⟩ := mark
  exact ⟨h, gd, res, phase, keep_founder_of_base res phase,
    used_of_terminal phase term⟩

end CollatzConjecture.B19Extraction
