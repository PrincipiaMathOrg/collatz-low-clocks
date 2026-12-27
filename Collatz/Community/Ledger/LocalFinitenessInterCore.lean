import Collatz.Community.Ledger.LocalFinitenessUnionCore

/- Local finiteness (lean-b2bb26e34e40), staged
   thirteenth slice. Intersection layer: capped sum
   over intersection at most min card times cap for
   nonnegative cap. NOT established: extrapolation,
   stock_floor / positive_period, attained F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessInterCore

open CollatzConjecture.LocalFinitenessSumCore

/-- Capped sum over intersection bound. -/
theorem capped_inter_sum_le {fee0 q cap : ℝ}
    {s t : Finset ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ s ∩ t, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s ∩ t, fee0 * q ^ k ≤
      min s.card t.card * cap := by
  calc ∑ k ∈ s ∩ t, fee0 * q ^ k
      ≤ (s ∩ t).card * cap :=
        capped_sum_le_card_mul hs
  _ ≤ min s.card t.card * cap := by
        have hcard : (s ∩ t).card ≤ min s.card t.card :=
          le_min (Finset.card_le_card Finset.inter_subset_left)
            (Finset.card_le_card Finset.inter_subset_right)
        have h' : ((s ∩ t).card : ℝ) ≤
            min s.card t.card := by
          exact_mod_cast hcard
        push_cast at h' ⊢
        nlinarith [Nat.cast_nonneg (α := ℝ) s.card,
          Nat.cast_nonneg (α := ℝ) t.card]

/-- Package: intersection sum bound. -/
theorem inter_package {fee0 q cap : ℝ}
    {s t : Finset ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ s ∩ t, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s ∩ t, fee0 * q ^ k ≤
      min s.card t.card * cap :=
  capped_inter_sum_le hcap hs

end CollatzConjecture.LocalFinitenessInterCore
