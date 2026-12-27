import Collatz.Community.Ledger.LocalFinitenessSymmDiffCore

/- Local finiteness (lean-b2bb26e34e40) staged slice.
   Split layer: capped sum over s equals capped sums
   over s\\t plus t, bounded by card s times cap.
   NOT established: extrapolation, stock_floor, F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessSplitCore

open CollatzConjecture.LocalFinitenessSumCore

theorem capped_split_le {fee0 q cap : ℝ}
    {s t : Finset ℕ} (hts : t ⊆ s)
    (hs : ∀ k ∈ s, fee0 * q ^ k ≤ cap) :
    (∑ k ∈ s \ t, fee0 * q ^ k) +
      (∑ k ∈ t, fee0 * q ^ k) ≤ s.card * cap := by
  have h := Finset.sum_sdiff hts (f := fun k => fee0 * q ^ k)
  have hle := capped_sum_le_card_mul hs
  linarith

theorem split_package {fee0 q cap : ℝ}
    {s t : Finset ℕ} (hts : t ⊆ s)
    (hs : ∀ k ∈ s, fee0 * q ^ k ≤ cap) :
    (∑ k ∈ s \ t, fee0 * q ^ k) +
      (∑ k ∈ t, fee0 * q ^ k) ≤ s.card * cap :=
  capped_split_le hts hs

end CollatzConjecture.LocalFinitenessSplitCore
