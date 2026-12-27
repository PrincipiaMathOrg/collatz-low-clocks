import Collatz.Community.Ledger.LocalFinitenessInterCore

/- Local finiteness (lean-b2bb26e34e40), staged
   fourteenth slice. Difference layer: capped sum over
   s \ t at most (card s - card t) * cap when t subset s
   and cap nonnegative. NOT established: extrapolation,
   stock_floor / positive_period, attained F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessDiffCore

open CollatzConjecture.LocalFinitenessSumCore

/-- Capped sum over difference bound. -/
theorem capped_diff_sum_le {fee0 q cap : ℝ}
    {s t : Finset ℕ} (hcap : 0 ≤ cap) (hts : t ⊆ s)
    (hs : ∀ k ∈ s \ t, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s \ t, fee0 * q ^ k ≤
      (s.card - t.card) * cap := by
  have hcard : (s \ t).card = s.card - t.card :=
    Finset.card_sdiff_of_subset hts
  have hle : t.card ≤ s.card := Finset.card_le_card hts
  calc ∑ k ∈ s \ t, fee0 * q ^ k
      ≤ (s \ t).card * cap :=
        capped_sum_le_card_mul hs
  _ = (s.card - t.card) * cap := by
        rw [hcard, Nat.cast_sub hle]

/-- Package: difference sum bound. -/
theorem diff_package {fee0 q cap : ℝ}
    {s t : Finset ℕ} (hcap : 0 ≤ cap) (hts : t ⊆ s)
    (hs : ∀ k ∈ s \ t, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s \ t, fee0 * q ^ k ≤
      (s.card - t.card) * cap :=
  capped_diff_sum_le hcap hts hs

end CollatzConjecture.LocalFinitenessDiffCore
