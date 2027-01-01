import Collatz.Community.Ledger.InverseDebtCensusCardCore

/- Inverse debt (lean-e61be0fbb845), staged tenth slice.
   Clock-bound layer: H clock at least 303, R clock at
   least 329, both exceed K, and R exceeds H by 26 at
   every K. NOT established here: the census itself,
   Wallet/debt instantiation, or the CRT identification.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockBoundCore

open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtExtensionClockCore

/-- H clock lower bound. -/
theorem Hclock_ge (K : ℕ) : 303 ≤ Hclock K := by
  simp only [Hclock]; omega

/-- R clock lower bound. -/
theorem Rclock_ge (K : ℕ) : 329 ≤ Rclock K := by
  simp only [Rclock, Hclock]; omega

/-- Both clocks exceed K. -/
theorem clocks_gt_K (K : ℕ) :
    K < Hclock K ∧ K < Rclock K := by
  have h := clock_formulas K
  omega

/-- R clock exceeds H clock, with exact gap. -/
theorem Rclock_gt_Hclock (K : ℕ) :
    Hclock K < Rclock K ∧ Rclock K = Hclock K + 26 := by
  constructor
  · simp only [Rclock, Hclock]; omega
  · simp only [Rclock, Hclock]

/-- Package: clock bounds at every K. -/
theorem clock_bound_package (K : ℕ) :
    303 ≤ Hclock K ∧ 329 ≤ Rclock K ∧
    K < Hclock K ∧ Hclock K < Rclock K :=
  ⟨Hclock_ge K, Rclock_ge K,
    (clocks_gt_K K).1, (Rclock_gt_Hclock K).1⟩

end CollatzConjecture.InverseDebtClockBoundCore
