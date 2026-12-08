import Collatz.Ledger.TriplingLateClockSignedCutoff
import Collatz.Ledger.TriplingLateClockLinear

namespace CollatzConjecture

/-- On the late profiles the short clock steps extend the existing
upper cutoff under the same comparison budget. -/
theorem triplingAgreement_of_lateClockCutoffExtension {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u g v : ℕ} (hprofile : TriplingLateClockSignedProfile d D) (hg : 66 ≤ g)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases h79 : 79 ≤ g
  · exact triplingAgreement_of_lateClockCutoff hp hW hprofile h79 hv hshape hbelow
  by_cases h78 : g = 78
  · subst g
    exact triplingAgreement_of_lateClock78 hp hW hprofile hv hshape hbelow
  by_cases h77 : g = 77
  · subst g
    exact triplingAgreement_of_lateClock77 hp hW hprofile hv hshape hbelow
  have h76 : g ≤ 76 := by omega
  interval_cases g
  · exact triplingAgreement_of_lateClock66 hp hW hprofile hv hshape hbelow
  · exact triplingAgreement_of_lateClock67 hp hW hprofile hv hshape hbelow
  · exact triplingAgreement_of_lateClock68 hp hW hprofile hv hshape hbelow
  · exact triplingAgreement_of_lateClock69 hp hW hprofile hv hshape hbelow
  · exact triplingAgreement_of_lateClock70 hp hW hprofile hv hshape hbelow
  · exact triplingAgreement_of_lateClock71 hp hW hprofile hv hshape hbelow
  · exact triplingAgreement_of_lateClock72 hp hW hprofile hv hshape hbelow
  · exact triplingAgreement_of_lateClock73 hp hW hprofile hv hshape hbelow
  · exact triplingAgreement_of_lateClock74 hp hW hprofile hv hshape hbelow
  · exact triplingAgreement_of_lateClock75 hp hW hprofile hv hshape hbelow
  · exact triplingAgreement_of_lateClock76 hp hW hprofile hv hshape hbelow

#print axioms triplingAgreement_of_lateClockCutoffExtension

end CollatzConjecture
