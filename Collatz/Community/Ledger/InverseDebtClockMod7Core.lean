import Collatz.Community.Ledger.InverseDebtClockSqDiffCore

/- Staged slice (lean-e61be0fbb845): clock residues mod 7.
   NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockMod7Core
open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore
theorem clock_mod7 (K : ℕ) : Hclock K % 7 = (K + 2) % 7 ∧ Rclock K % 7 = K % 7 := by
  have h := clock_formulas K; omega
theorem mod7_package (K : ℕ) : Hclock K % 7 = (K + 2) % 7 := (clock_mod7 K).1
end CollatzConjecture.InverseDebtClockMod7Core
