import Collatz.Community.Ledger.LocalFinitenessShiftCore

/- Local finiteness (lean-b2bb26e34e40), staged
   twelfth slice. Union layer: capped sum over a union
   of capped finsets is at most (card s + card t) * cap
   for nonnegative cap. NOT established: extrapolation,
   stock_floor / positive_period, attained F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessUnionCore

open CollatzConjecture.LocalFinitenessSumCore

/-- Capped sum over union bound. -/
theorem capped_union_sum_le {fee0 q cap : ℝ}
    {s t : Finset ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ s ∪ t, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s ∪ t, fee0 * q ^ k ≤
      (s.card + t.card) * cap := by
  calc ∑ k ∈ s ∪ t, fee0 * q ^ k
      ≤ (s ∪ t).card * cap :=
        capped_sum_le_card_mul hs
  _ ≤ (s.card + t.card) * cap := by
        have hcard : (s ∪ t).card ≤ s.card + t.card :=
          Finset.card_union_le s t
        have h' : ((s ∪ t).card : ℝ) ≤
            s.card + t.card := by
          exact_mod_cast hcard
        push_cast at h' ⊢
        nlinarith

/-- Package: union sum bound. -/
theorem union_package {fee0 q cap : ℝ}
    {s t : Finset ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ s ∪ t, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s ∪ t, fee0 * q ^ k ≤
      (s.card + t.card) * cap :=
  capped_union_sum_le hcap hs

end CollatzConjecture.LocalFinitenessUnionCore
