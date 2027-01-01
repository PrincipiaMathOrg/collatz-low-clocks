import Collatz.Community.Ledger.InverseDebtClockMod7Core

/- Staged slice (lean-e61be0fbb845): clock residues mod 9.
   NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockMod9Core
open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore
theorem clock_mod9 (K : ℕ) : Hclock K % 9 = (K + 6) % 9 ∧ Rclock K % 9 = (K + 5) % 9 := by
  have h := clock_formulas K; omega
theorem mod9_package (K : ℕ) : Hclock K % 9 = (K + 6) % 9 := (clock_mod9 K).1
end CollatzConjecture.InverseDebtClockMod9Core
