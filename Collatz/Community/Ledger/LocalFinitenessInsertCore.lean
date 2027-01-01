import Collatz.Community.Ledger.LocalFinitenessSplitCore

/- Local finiteness (lean-b2bb26e34e40) staged slice.
   Insert layer: capped sum over insert a s bounded
   by (card s + 1) times cap, cap nonnegative.
   NOT established: extrapolation, stock_floor, F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessInsertCore

open CollatzConjecture.LocalFinitenessSumCore

theorem capped_insert_le {fee0 q cap : ℝ}
    {s : Finset ℕ} {a : ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ insert a s, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ insert a s, fee0 * q ^ k ≤
      (s.card + 1) * cap := by
  have h := capped_sum_le_card_mul hs
  have hc : (insert a s).card ≤ s.card + 1 :=
    Finset.card_insert_le a s
  have hc' : ((insert a s).card : ℝ) ≤ s.card + 1 := by
    exact_mod_cast hc
  calc ∑ k ∈ insert a s, fee0 * q ^ k
      ≤ (insert a s).card * cap := h
    _ ≤ (s.card + 1) * cap :=
        mul_le_mul_of_nonneg_right hc' hcap

theorem insert_package {fee0 q cap : ℝ}
    {s : Finset ℕ} {a : ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ insert a s, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ insert a s, fee0 * q ^ k ≤
      (s.card + 1) * cap :=
  capped_insert_le hcap hs

end CollatzConjecture.LocalFinitenessInsertCore
