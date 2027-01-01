import Collatz.Community.Ledger.LocalFinitenessEraseCore

/- Local finiteness (lean-b2bb26e34e40) staged slice.
   Filter layer: capped sum over filter p s bounded
   by card s times cap.
   NOT established: extrapolation, stock_floor, F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessFilterCore

open CollatzConjecture.LocalFinitenessSumCore

theorem capped_filter_le {fee0 q cap : ℝ}
    {s : Finset ℕ} {p : ℕ → Prop} [DecidablePred p]
    (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ s.filter p, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s.filter p, fee0 * q ^ k ≤ s.card * cap := by
  have h := capped_sum_le_card_mul hs
  have hc : (s.filter p).card ≤ s.card :=
    Finset.card_le_card (Finset.filter_subset p s)
  have hc' : ((s.filter p).card : ℝ) ≤ s.card := by
    exact_mod_cast hc
  calc ∑ k ∈ s.filter p, fee0 * q ^ k
      ≤ (s.filter p).card * cap := h
    _ ≤ s.card * cap :=
        mul_le_mul_of_nonneg_right hc' hcap

theorem filter_package {fee0 q cap : ℝ}
    {s : Finset ℕ} {p : ℕ → Prop} [DecidablePred p]
    (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ s.filter p, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s.filter p, fee0 * q ^ k ≤ s.card * cap :=
  capped_filter_le hcap hs

end CollatzConjecture.LocalFinitenessFilterCore
