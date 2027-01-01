import Collatz.Community.Ledger.InverseDebtExtensionClockCore

/- Inverse debt (lean-e61be0fbb845), staged seventh slice.
   Clock-step layer over the landed extension-clock core:
   each unit step in K advances both clocks by exactly one,
   clock differences equal K differences, and a census
   where only self can be bounded has bounded-probe count
   zero or one. NOT established here: the census itself,
   Wallet/debt instantiation, or the CRT identification.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtStepCore

open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtCensusCore
open CollatzConjecture.InverseDebtExtensionClockCore

/-- Unit K step advances H clock by exactly one. -/
theorem Hclock_succ (K : ℕ) :
    Hclock (K + 1) = Hclock K + 1 := by
  simp only [Hclock]; omega

/-- Unit K step advances R clock by exactly one. -/
theorem Rclock_succ (K : ℕ) :
    Rclock (K + 1) = Rclock K + 1 := by
  simp only [Rclock, Hclock]; omega

/-- Clock difference equals K difference (ordered form). -/
theorem Hclock_sub_of_le {a b : ℕ} (hab : a ≤ b) :
    Hclock b - Hclock a = b - a := by
  simp only [Hclock]; omega

/-- R clock difference equals K difference (ordered form). -/
theorem Rclock_sub_of_le {a b : ℕ} (hab : a ≤ b) :
    Rclock b - Rclock a = b - a := by
  simp only [Rclock, Hclock]; omega

/-- Only-self census: bounded count is zero or one. -/
theorem bounded_card_zero_or_one {α : Type} [DecidableEq α]
    {bounded : α → Prop} [DecidablePred bounded]
    {probes : Finset α} {self : α}
    (honly : ∀ x ∈ probes, bounded x → x = self) :
    (probes.filter bounded).card = 0 ∨
    (probes.filter bounded).card = 1 := by
  have h := bounded_card_le_one honly
  omega

/-- Package: clock steps and census dichotomy. -/
theorem step_package (K : ℕ) :
    Hclock (K + 1) = Hclock K + 1 ∧
    Rclock (K + 1) = Rclock K + 1 ∧
    Rclock K - Hclock K = 26 :=
  ⟨Hclock_succ K, Rclock_succ K, clock_gap K⟩

end CollatzConjecture.InverseDebtStepCore
