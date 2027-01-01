import Collatz.Community.Ledger.InverseDebtStepCore

/- Inverse debt (lean-e61be0fbb845), staged eighth slice.
   Clock monotonicity layer over the landed step core: both
   clocks are strictly monotone and injective in K, clock
   order reflects K order, and H clock values determine K.
   NOT established here: the census itself, Wallet/debt
   instantiation, or the CRT identification. Collatz is
   not proved. -/

namespace CollatzConjecture.InverseDebtMonoCore

open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore

/-- H clock is strictly monotone. -/
theorem Hclock_strictMono : StrictMono Hclock := by
  intro a b hab
  simp only [Hclock]
  omega

/-- R clock is strictly monotone. -/
theorem Rclock_strictMono : StrictMono Rclock := by
  intro a b hab
  simp only [Rclock, Hclock]
  omega

/-- H clock is injective. -/
theorem Hclock_injective : Function.Injective Hclock :=
  Hclock_strictMono.injective

/-- R clock is injective. -/
theorem Rclock_injective : Function.Injective Rclock :=
  Rclock_strictMono.injective

/-- H clock order reflects K order. -/
theorem Hclock_le_iff {a b : ℕ} :
    Hclock a ≤ Hclock b ↔ a ≤ b := by
  simp only [Hclock]
  omega

/-- H clock value determines K exactly. -/
theorem K_eq_of_Hclock_eq {a b : ℕ}
    (h : Hclock a = Hclock b) : a = b :=
  Hclock_injective h

/-- Package: monotonicity and injectivity of both clocks. -/
theorem mono_package :
    StrictMono Hclock ∧ StrictMono Rclock ∧
    Function.Injective Hclock ∧
    Function.Injective Rclock :=
  ⟨Hclock_strictMono, Rclock_strictMono,
    Hclock_injective, Rclock_injective⟩

end CollatzConjecture.InverseDebtMonoCore
