import Collatz.Community.Ledger.Row314M331MiddleDonor

namespace CollatzConjecture.Row314M331MiddleDonorClient
open Row314M331MiddleDonor

theorem paid_at_input (n : ℕ) :
    Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high Row314TwoFamilyIndependentPointed.fee)
      (80509935+127401984*(863645+1048576*(165714+531441*n))) := paid n

theorem cheaper_at_zero : stock (80601827541820438357810) < stock (6375730498913530768690) := by
  exact cheaper 0

theorem excluded_at_input (n : ℕ) (F Keep Extra : ℕ → Prop) :
    ¬ Row314CostedPointed.Residual Row314FootRank.high Row314TwoFamilyIndependentPointed.fee
        F Keep Extra (80509935+127401984*(863645+1048576*(165714+531441*n))) :=
  not_residual F Keep Extra n

#print axioms contacts
#print axioms paid

end CollatzConjecture.Row314M331MiddleDonorClient
