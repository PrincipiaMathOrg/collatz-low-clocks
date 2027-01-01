import Collatz.Community.Ledger.InverseDebtClockProdCore

/- Staged slice (lean-e61be0fbb845): clock residues mod 11.
   NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockMod11Core
open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore
theorem clock_mod11 (K : ℕ) : Hclock K % 11 = (K + 6) % 11 ∧ Rclock K % 11 = (K + 10) % 11 := by
  have h := clock_formulas K; omega
theorem mod11_package (K : ℕ) : Hclock K % 11 = (K + 6) % 11 := (clock_mod11 K).1
end CollatzConjecture.InverseDebtClockMod11Core
