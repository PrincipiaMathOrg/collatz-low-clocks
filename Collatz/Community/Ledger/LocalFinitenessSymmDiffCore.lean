import Collatz.Community.Ledger.LocalFinitenessDiffCore

/- Local finiteness (lean-b2bb26e34e40) staged slice.
   Symmetric-difference layer: capped sums over s\\t
   and t\\s each bounded by card-difference times cap
   under respective subset hypotheses.
   NOT established: extrapolation, stock_floor, F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessSymmDiffCore

open CollatzConjecture.LocalFinitenessDiffCore

theorem capped_symm_diff_le {fee0 q cap : ℝ}
    {s t : Finset ℕ} (hcap : 0 ≤ cap)
    (hts : t ⊆ s) (hst : s ⊆ t)
    (hs : ∀ k ∈ s \ t, fee0 * q ^ k ≤ cap)
    (ht : ∀ k ∈ t \ s, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s \ t, fee0 * q ^ k ≤
        (s.card - t.card) * cap ∧
    ∑ k ∈ t \ s, fee0 * q ^ k ≤
        (t.card - s.card) * cap :=
  ⟨capped_diff_sum_le hcap hts hs,
    capped_diff_sum_le hcap hst ht⟩

theorem symm_diff_package {fee0 q cap : ℝ}
    {s t : Finset ℕ} (hcap : 0 ≤ cap) (hts : t ⊆ s)
    (hs : ∀ k ∈ s \ t, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s \ t, fee0 * q ^ k ≤
      (s.card - t.card) * cap :=
  capped_diff_sum_le hcap hts hs

end CollatzConjecture.LocalFinitenessSymmDiffCore
