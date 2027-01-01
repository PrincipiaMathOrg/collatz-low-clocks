import Collatz.Community.Ledger.InverseDebtClockGapCore

/- Inverse debt (lean-e61be0fbb845) staged slice.
   Clock-step layer: seven-step and twenty-six-step
   clock increments. NOT established: census,
   Wallet/debt, CRT. Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockStepCore

open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore

theorem clock_steps (K : ℕ) :
    Hclock (K + 7) = Hclock K + 7 ∧
    Rclock (K + 7) = Rclock K + 7 ∧
    Rclock (K + 26) = Hclock K + 52 := by
  have h1 := clock_formulas K
  have h2 := clock_formulas (K + 7)
  have h3 := clock_formulas (K + 26)
  omega

theorem step_package (K : ℕ) :
    Hclock (K + 7) = Hclock K + 7 :=
  (clock_steps K).1

end CollatzConjecture.InverseDebtClockStepCore
