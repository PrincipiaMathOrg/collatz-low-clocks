import Collatz.Community.Ledger.SignedReturnOrderCore

/- Seven signed return certificates (lean-fd9633cc5392), staged
   eighth slice. Extremal-clock layer over the landed order
   core: among seven Paid clocks in the same mu window, an
   earliest and a latest clock are attained, every clock lies
   between them, and the total spread is at most 1776. NOT
   established here: the jet lift in situ, calledZ source
   proofs, original fees, or mu = log_6 B + O(1).
   Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnExtremalCore

open CollatzConjecture.SignedReturnOrderCore

/-- An earliest of the seven clocks is attained. -/
theorem seven_clock_min_attained {mu : ℕ → ℕ} :
    ∃ i ∈ Finset.range 7, ∀ j ∈ Finset.range 7, mu i ≤ mu j := by
  obtain ⟨i, hi, hmin⟩ :=
    Finset.exists_min_image (Finset.range 7) mu
      ⟨0, by simp⟩
  exact ⟨i, hi, hmin⟩

/-- A latest of the seven clocks is attained. -/
theorem seven_clock_max_attained {mu : ℕ → ℕ} :
    ∃ i ∈ Finset.range 7, ∀ j ∈ Finset.range 7, mu j ≤ mu i := by
  obtain ⟨i, hi, hmax⟩ :=
    Finset.exists_max_image (Finset.range 7) mu
      ⟨0, by simp⟩
  exact ⟨i, hi, hmax⟩

/-- Earliest/latest package with spread bound in the window. -/
theorem seven_extremal_package {h : ℕ} {mu : ℕ → ℕ}
    (hlo : ∀ i ∈ Finset.range 7, h < mu i)
    (hhi : ∀ i ∈ Finset.range 7, mu i ≤ h + 1777) :
    ∃ i ∈ Finset.range 7, ∃ j ∈ Finset.range 7,
      (∀ k ∈ Finset.range 7, mu i ≤ mu k ∧ mu k ≤ mu j) ∧
      mu j ≤ mu i + 1776 := by
  obtain ⟨i, hi, hmin⟩ := seven_clock_min_attained (mu := mu)
  obtain ⟨j, hj, hmax⟩ := seven_clock_max_attained (mu := mu)
  refine ⟨i, hi, j, hj,
    fun k hk => ⟨hmin k hk, hmax k hk⟩, ?_⟩
  exact (seven_clocks_pairwise_close hlo hhi (i := j) (j := i) hj hi).1

/-- Every clock is within 1776 of the earliest clock. -/
theorem seven_clock_within_of_min {h : ℕ} {mu : ℕ → ℕ}
    (hlo : ∀ i ∈ Finset.range 7, h < mu i)
    (hhi : ∀ i ∈ Finset.range 7, mu i ≤ h + 1777) :
    ∃ i ∈ Finset.range 7,
      ∀ k ∈ Finset.range 7, mu k ≤ mu i + 1776 := by
  obtain ⟨i, hi, j, hj, hbetween, hspread⟩ :=
    seven_extremal_package hlo hhi
  exact ⟨i, hi, fun k hk =>
    le_trans (hbetween k hk).2 hspread⟩

end CollatzConjecture.SignedReturnExtremalCore
