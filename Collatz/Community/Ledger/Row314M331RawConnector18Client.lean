import Collatz.Community.Ledger.Row314M331RawConnector18

namespace CollatzConjecture.Row314M331RawConnector18Client

open Row314M331MiddleDonor (issuer stock)
open Row314M331RawConnector18 (phase)

theorem paid_at_phase (t : ℕ) :
    Row314CommonRank.Paid stock (issuer (8799377149148295 + 3^34 * t)) :=
  Row314M331RawConnector18.paid t

theorem phase_mod_27 (t : ℕ) : phase t % 27 = 21 := by
  dsimp [phase]
  omega

theorem original_issuer_parameter (t : ℕ) :
    7370 + 11664 * phase t = 102635935067665720250 + 194522647344910860816 * t := by
  dsimp [phase]
  omega

theorem excluded_at_phase (F Keep Extra : ℕ → Prop) (t : ℕ) :
    ¬ Row314CostedPointed.Residual Row314FootRank.high Row314TwoFamilyIndependentPointed.fee
      F Keep Extra (issuer (8799377149148295 + 3^34 * t)) :=
  Row314M331RawConnector18.not_residual F Keep Extra t

#print axioms paid_at_phase
#print axioms phase_mod_27
#print axioms original_issuer_parameter
#print axioms excluded_at_phase

end CollatzConjecture.Row314M331RawConnector18Client
