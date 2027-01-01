import Collatz.Community.Ledger.InverseDebtClockOrderCore

/- Inverse debt (lean-e61be0fbb845), staged fourteenth
   slice. Clock-injectivity layer: both clocks are
   injective in K, and equal clocks force equal K.
   NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockInjectiveCore

open CollatzConjecture.InverseDebtExtensionCore

/-- Both clocks injective in K. -/
theorem clocks_injective :
    Function.Injective Hclock ∧
    Function.Injective Rclock :=
  ⟨CollatzConjecture.InverseDebtClockOrderCore.clocks_strictMono.1.injective,
    CollatzConjecture.InverseDebtClockOrderCore.clocks_strictMono.2.injective⟩

/-- Equal H clocks force equal K. -/
theorem K_eq_of_Hclock_eq {a b : ℕ}
    (h : Hclock a = Hclock b) : a = b :=
  clocks_injective.1 h

/-- Package: injectivity. -/
theorem injective_package :
    Function.Injective Hclock ∧
    Function.Injective Rclock :=
  clocks_injective

end CollatzConjecture.InverseDebtClockInjectiveCore
