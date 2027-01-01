import Collatz.Community.Ledger.InverseDebtClockBoundCore

/- Inverse debt (lean-e61be0fbb845), staged eleventh
   slice. Clock-parity layer: Hclock K + K and
   Rclock K + K are odd at every K, and both clocks
   step by exactly 2 when K steps by 2. NOT established
   here: census, Wallet/debt, CRT. Collatz not proved. -/

namespace CollatzConjecture.InverseDebtClockParityCore

open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore

/-- H clock plus K is odd. -/
theorem Hclock_add_K_odd (K : ℕ) :
    Odd (Hclock K + K) := by
  have h := (clock_formulas K).1
  rw [h]; exact ⟨151 + K, by omega⟩

/-- R clock plus K is odd. -/
theorem Rclock_add_K_odd (K : ℕ) :
    Odd (Rclock K + K) := by
  have h := (clock_formulas K).2
  rw [h]; exact ⟨164 + K, by omega⟩

/-- Both clocks step by 2 when K steps by 2. -/
theorem clocks_step_two (K : ℕ) :
    Hclock (K + 2) = Hclock K + 2 ∧
    Rclock (K + 2) = Rclock K + 2 := by
  have h1 := (clock_formulas (K + 2)).1
  have h2 := (clock_formulas K).1
  have h3 := (clock_formulas (K + 2)).2
  have h4 := (clock_formulas K).2
  omega

/-- Package: parity at every K. -/
theorem parity_package (K : ℕ) :
    Odd (Hclock K + K) ∧ Odd (Rclock K + K) :=
  ⟨Hclock_add_K_odd K, Rclock_add_K_odd K⟩

end CollatzConjecture.InverseDebtClockParityCore
