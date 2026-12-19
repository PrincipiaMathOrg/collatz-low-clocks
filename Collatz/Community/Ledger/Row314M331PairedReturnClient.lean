import Collatz.Community.Ledger.Row314M331PairedReturn

namespace CollatzConjecture.Row314M331PairedReturnClient

open Row314M331MiddleDonor (issuer owner stock)
open Row314M331PairedReturn (helper ReturnChain)

theorem paid_at_phase (n : ℕ) :
    Row314CommonRank.Paid stock (issuer (402367854764929320 + 3^37 * n)) :=
  Row314M331PairedReturn.paid n

theorem lower_contact (n : ℕ) :
    shortcutStep^[54] (helper n) =
      23186861362 + 36691771392 * (402367854764929320 + 3^37 * n) :=
  Row314M331PairedReturn.lower n

theorem excluded_at_phase (F Keep Extra : ℕ → Prop) (n : ℕ) :
    ¬ Row314CostedPointed.Residual Row314FootRank.high Row314TwoFamilyIndependentPointed.fee
      F Keep Extra (issuer (402367854764929320 + 3^37 * n)) :=
  Row314M331PairedReturn.not_residual F Keep Extra n

theorem paid_after_chain (s c b k : ℕ)
    (lo : shortcutStep^[24] c = owner s)
    (hi : shortcutStep^[24] (9 * c - 1) = 9 * owner s - 1)
    (budget : 2^30 * c < 2^65 * owner s)
    (chain : ReturnChain b (Row314M331ReturnLicence.donor k) c) :
    Row314CommonRank.Paid stock (issuer s) :=
  Row314M331PairedReturn.paid_chain s c b k lo hi budget chain

#print axioms paid_at_phase
#print axioms lower_contact
#print axioms excluded_at_phase
#print axioms paid_after_chain

end CollatzConjecture.Row314M331PairedReturnClient
