import Collatz.Community.Ledger.InverseDebtClockMod13Core

/- Staged slice (lean-e61be0fbb845): clock residues mod 17.
   NOT established: census, Wallet/debt, CRT.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockMod17Core
open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore
theorem clock_mod17 (K : ℕ) : Hclock K % 17 = (K + 14) % 17 ∧ Rclock K % 17 = (K + 6) % 17 := by
  have h := clock_formulas K; omega
theorem mod17_package (K : ℕ) : Hclock K % 17 = (K + 14) % 17 := (clock_mod17 K).1
end CollatzConjecture.InverseDebtClockMod17Core
