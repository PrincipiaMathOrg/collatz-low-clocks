import Collatz.Community.Ledger.LocalFinitenessInsertCore

/- Local finiteness (lean-b2bb26e34e40) staged slice.
   Erase layer: capped sum over erase s a bounded
   by card s times cap.
   NOT established: extrapolation, stock_floor, F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessEraseCore

open CollatzConjecture.LocalFinitenessSumCore

theorem capped_erase_le {fee0 q cap : ℝ}
    {s : Finset ℕ} {a : ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ s.erase a, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s.erase a, fee0 * q ^ k ≤ s.card * cap := by
  have h := capped_sum_le_card_mul hs
  have hc : (s.erase a).card ≤ s.card :=
    Finset.card_erase_le
  have hc' : ((s.erase a).card : ℝ) ≤ s.card := by
    exact_mod_cast hc
  calc ∑ k ∈ s.erase a, fee0 * q ^ k
      ≤ (s.erase a).card * cap := h
    _ ≤ s.card * cap :=
        mul_le_mul_of_nonneg_right hc' hcap

theorem erase_package {fee0 q cap : ℝ}
    {s : Finset ℕ} {a : ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ s.erase a, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s.erase a, fee0 * q ^ k ≤ s.card * cap :=
  capped_erase_le hcap hs

end CollatzConjecture.LocalFinitenessEraseCore
