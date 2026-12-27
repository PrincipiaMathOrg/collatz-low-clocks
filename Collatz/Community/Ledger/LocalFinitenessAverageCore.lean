import Collatz.Community.Ledger.LocalFinitenessSumCore

/- Local finiteness (lean-b2bb26e34e40), staged ninth slice.
   Capped-average layer over the landed sum core: over a
   nonempty finset of capped indices the average capped
   fee is at most cap, and the capped sum is positive.
   NOT established here: extrapolation, stock_floor /
   positive_period instantiation, or attained F in situ.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessAverageCore

open CollatzConjecture.LocalFinitenessSumCore

/-- Average capped fee over a nonempty capped finset
    is at most cap. -/
theorem capped_average_le {fee0 q cap : ℝ}
    {s : Finset ℕ} (hne : s.Nonempty)
    (hs : ∀ k ∈ s, fee0 * q ^ k ≤ cap) :
    (∑ k ∈ s, fee0 * q ^ k) / s.card ≤ cap := by
  have hcard : (0 : ℝ) < s.card := by
    exact_mod_cast Finset.card_pos.mpr hne
  rw [div_le_iff₀ hcard]
  have h := capped_sum_le_card_mul hs
  calc ∑ k ∈ s, fee0 * q ^ k ≤ s.card * cap := h
  _ = cap * s.card := by ring

/-- Capped sum over a nonempty capped finset is
    positive when fee0 and q are positive. -/
theorem capped_sum_pos {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 0 < q)
    {s : Finset ℕ} (hne : s.Nonempty)
    (hs : ∀ k ∈ s, fee0 * q ^ k ≤ cap) :
    0 < ∑ k ∈ s, fee0 * q ^ k := by
  apply Finset.sum_pos
  · intro k _
    positivity
  · exact hne

/-- Package: average bound and sum positivity. -/
theorem average_package {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 0 < q)
    {s : Finset ℕ} (hne : s.Nonempty)
    (hs : ∀ k ∈ s, fee0 * q ^ k ≤ cap) :
    (∑ k ∈ s, fee0 * q ^ k) / s.card ≤ cap ∧
    0 < ∑ k ∈ s, fee0 * q ^ k :=
  ⟨capped_average_le hne hs,
    capped_sum_pos hf hq hne hs⟩

end CollatzConjecture.LocalFinitenessAverageCore
