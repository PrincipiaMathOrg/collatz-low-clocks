import Collatz.Community.Ledger.InverseDebtClockParityCore

/- Inverse debt (lean-e61be0fbb845), staged twelfth
   slice. Clock-shift layer: R clock at K equals H
   clock at K+26, and H clock at K+26 exceeds H clock
   at K by 26. NOT established: census, Wallet/debt,
   CRT. Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockShiftCore

open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore

/-- R clock is H clock shifted by 26. -/
theorem Rclock_eq_Hclock_shift (K : ℕ) :
    Rclock K = Hclock (K + 26) := by
  have h1 := (clock_formulas K).2
  have h2 := (clock_formulas (K + 26)).1
  omega

/-- H clock shift by 26 adds exactly 26. -/
theorem Hclock_shift_26 (K : ℕ) :
    Hclock (K + 26) = Hclock K + 26 := by
  have h1 := (clock_formulas (K + 26)).1
  have h2 := (clock_formulas K).1
  omega

/-- Package: shift identities. -/
theorem shift_package (K : ℕ) :
    Rclock K = Hclock (K + 26) ∧
    Hclock (K + 26) = Hclock K + 26 :=
  ⟨Rclock_eq_Hclock_shift K, Hclock_shift_26 K⟩

end CollatzConjecture.InverseDebtClockShiftCore
