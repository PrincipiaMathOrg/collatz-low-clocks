import Collatz.Community.Ledger.InverseDebtClockInjectiveCore

/- Inverse debt (lean-e61be0fbb845) staged slice.
   Clock-gap layer: Rclock exceeds Hclock by 26 and
   Hclock (K+26) = Rclock K. NOT established: census,
   Wallet/debt, CRT. Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockGapCore

open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore

theorem clock_gap (K : ℕ) :
    Rclock K = Hclock K + 26 ∧
    Hclock (K + 26) = Rclock K ∧
    Hclock (K + 1) = Hclock K + 1 := by
  have h1 := clock_formulas K
  have h2 := clock_formulas (K + 26)
  have h3 := clock_formulas (K + 1)
  omega

theorem gap_package (K : ℕ) :
    Rclock K = Hclock K + 26 :=
  (clock_gap K).1

end CollatzConjecture.InverseDebtClockGapCore
