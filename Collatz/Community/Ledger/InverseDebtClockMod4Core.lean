import Collatz.Community.Ledger.InverseDebtClockMod3Core

/- Staged slice (lean-e61be0fbb845): clock residues mod 4.
   NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockMod4Core
open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore
theorem clock_mod4 (K : ℕ) : Hclock K % 4 = (K + 3) % 4 ∧ Rclock K % 4 = (K + 1) % 4 := by
  have h := clock_formulas K; omega
theorem mod4_package (K : ℕ) : Rclock K % 4 = (K + 1) % 4 := (clock_mod4 K).2
end CollatzConjecture.InverseDebtClockMod4Core
