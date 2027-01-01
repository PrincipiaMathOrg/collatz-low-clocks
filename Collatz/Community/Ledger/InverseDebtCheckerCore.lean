import Collatz.Community.Ledger.InverseDebtClockCore

/- Inverse-debt rectangle (lean-e61be0fbb845), staged fourth
   slice. Checker-composition layer over the landed clock core:
   a checker passing every probe in a census certifies the
   census, checker conjunctions compose, the seven-clock
   K = 366 parameters are (H, R) = (669, 695) with gap 26, and
   a census checker that bounds only self leaves every non-self
   probe unbounded. NOT established: the 1832-probe census,
   WalletInverseDebt / WalletActualDebt instantiation, CRT
   chart identification, or extension checkers in situ.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtCheckerCore

open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtClockCore
open CollatzConjecture.InverseDebtRectangleCore

/-- Seven-clock K = 366 parameters. -/
theorem seven_clock_params :
    Hclock 366 = 669 ∧ Rclock 366 = 695 ∧ Rclock 366 - Hclock 366 = 26 := by
  refine ⟨rfl, rfl, rfl⟩

/-- Checker conjunction: passing both checkers on every probe
    is passing the combined checker. -/
theorem checker_and {α : Type} {checkA checkB : α → Prop}
    (probes : Finset α)
    (hA : ∀ x ∈ probes, checkA x) (hB : ∀ x ∈ probes, checkB x) :
    ∀ x ∈ probes, checkA x ∧ checkB x :=
  fun x hx => ⟨hA x hx, hB x hx⟩

/-- A checker passing a sub-census passes any census it
    contains pointwise via restriction. -/
theorem checker_restrict {α : Type} {check : α → Prop}
    {probes sub : Finset α} (hsub : sub ⊆ probes)
    (h : ∀ x ∈ probes, check x) :
    ∀ x ∈ sub, check x :=
  fun x hx => h x (hsub hx)

/-- Census checker bounding only self: every non-self probe
    in the census is unbounded. -/
theorem checker_only_self {α : Type} {bounded : α → Prop}
    {probes : Finset α} {self : α}
    (honly : ∀ x ∈ probes, bounded x → x = self) :
    ∀ x ∈ probes, x ≠ self → ¬ bounded x :=
  fun x hx hne hb => hne (honly x hx hb)

/-- Extension checker clocks: H and R at each extension K
    exceed the base clocks. -/
theorem extension_clocks_gt_base :
    Hclock 161 < Hclock 186 ∧ Hclock 186 < Hclock 366 ∧
    Hclock 366 < Hclock 651 ∧ Hclock 651 < Hclock 1005 ∧
    Rclock 161 < Rclock 1005 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Hclock, Rclock] <;> omega

end CollatzConjecture.InverseDebtCheckerCore
