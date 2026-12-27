import Collatz.Community.Ledger.InverseDebtCheckerCore

/- Inverse debt (lean-e61be0fbb845), staged fifth slice.
   Clock-monotonicity and census-checker layer over the landed
   checker core: H and R clocks are strictly increasing in K
   with constant gap 26, a checker passing two sub-censuses
   passes their union, and a census where only self can be
   bounded has at most one bounded probe. NOT established
   here: the census itself, Wallet/debt instantiation, or the
   CRT identification. Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtCensusCore

open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtCheckerCore

/-- H clock is strictly increasing in K. -/
theorem Hclock_strictMono : StrictMono Hclock := by
  intro a b hab
  simp only [Hclock]
  omega

/-- R clock is strictly increasing in K. -/
theorem Rclock_strictMono : StrictMono Rclock := by
  intro a b hab
  simp only [Rclock, Hclock]
  omega

/-- The R-H clock gap is constantly 26. -/
theorem clock_gap (K : ℕ) : Rclock K - Hclock K = 26 := by
  simp only [Rclock]
  omega

/-- A checker passing two sub-censuses passes their union. -/
theorem checker_union {α : Type} {check : α → Prop}
    {probesA probesB : Finset α}
    (hA : ∀ x ∈ probesA, check x) (hB : ∀ x ∈ probesB, check x) :
    ∀ x : α, x ∈ probesA ∨ x ∈ probesB → check x := by
  intro x hx
  rcases hx with h | h
  · exact hA x h
  · exact hB x h

/-- A census where only self can be bounded has at most one
    bounded probe. -/
theorem bounded_card_le_one {α : Type} [DecidableEq α]
    {bounded : α → Prop} [DecidablePred bounded]
    {probes : Finset α} {self : α}
    (honly : ∀ x ∈ probes, bounded x → x = self) :
    (probes.filter bounded).card ≤ 1 := by
  have hsub : probes.filter bounded ⊆ {self} := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    simp only [Finset.mem_singleton]
    exact honly x hx.1 hx.2
  calc (probes.filter bounded).card ≤ ({self} : Finset α).card :=
        Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton self

/-- Package: base clocks and the constant gap. -/
theorem base_clock_package :
    Hclock 161 = 464 ∧ Rclock 161 = 490 ∧
      ∀ K : ℕ, Rclock K - Hclock K = 26 :=
  ⟨rfl, rfl, clock_gap⟩

end CollatzConjecture.InverseDebtCensusCore
