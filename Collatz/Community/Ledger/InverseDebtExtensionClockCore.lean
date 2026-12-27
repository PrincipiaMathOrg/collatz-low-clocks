import Collatz.Community.Ledger.InverseDebtCensusCore

/- Inverse debt (lean-e61be0fbb845), staged sixth slice.
   Extension-clock layer over the landed census core: exact
   H/R clock values at the extension parameters K = 186, 366,
   651, 1005 named in the part goal, clock ordering between
   successive extensions, and the general clock formulas.
   NOT established here: the census itself, Wallet/debt
   instantiation, or the CRT identification.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtExtensionClockCore

open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtCensusCore

/-- General clock formulas. -/
theorem clock_formulas (K : ℕ) :
    Hclock K = 303 + K ∧ Rclock K = 329 + K := by
  constructor <;> simp only [Hclock, Rclock] <;> omega

/-- Exact extension clocks at K = 186 and K = 366. -/
theorem extension_clocks_186_366 :
    Hclock 186 = 489 ∧ Rclock 186 = 515 ∧
    Hclock 366 = 669 ∧ Rclock 366 = 695 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact extension clocks at K = 651 and K = 1005. -/
theorem extension_clocks_651_1005 :
    Hclock 651 = 954 ∧ Rclock 651 = 980 ∧
    Hclock 1005 = 1308 ∧ Rclock 1005 = 1334 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Extension clocks strictly increase through the ladder. -/
theorem extension_ladder_mono :
    Hclock 161 < Hclock 186 ∧ Hclock 186 < Hclock 366 ∧
    Hclock 366 < Hclock 651 ∧ Hclock 651 < Hclock 1005 ∧
    Rclock 161 < Rclock 1005 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Hclock, Rclock] <;> omega

/-- Every extension R clock exceeds its H clock by 26. -/
theorem extension_gap_package :
    Rclock 186 - Hclock 186 = 26 ∧
    Rclock 366 - Hclock 366 = 26 ∧
    Rclock 651 - Hclock 651 = 26 ∧
    Rclock 1005 - Hclock 1005 = 26 :=
  ⟨clock_gap 186, clock_gap 366, clock_gap 651, clock_gap 1005⟩

end CollatzConjecture.InverseDebtExtensionClockCore
