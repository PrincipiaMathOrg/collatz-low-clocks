import Collatz.Community.Ledger.LocalFinitenessWindowCore

/- Local finiteness (lean-b2bb26e34e40), staged
   eleventh slice. Shift layer: capped sum over a
   shifted window image is at most window length times
   cap, via the subset-window bound. NOT established:
   extrapolation, stock_floor / positive_period
   instantiation, attained F. Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessShiftCore

open CollatzConjecture.LocalFinitenessSumCore
open CollatzConjecture.LocalFinitenessWindowCore

/-- Capped sum over shifted window at most n * cap. -/
theorem capped_shift_window_sum_le {fee0 q cap : ℝ}
    {n m : ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ (Finset.range n).image (· + m),
      fee0 * q ^ k ≤ cap) :
    ∑ k ∈ (Finset.range n).image (· + m),
      fee0 * q ^ k ≤ n * cap := by
  calc ∑ k ∈ (Finset.range n).image (· + m),
        fee0 * q ^ k
      ≤ ((Finset.range n).image (· + m)).card * cap :=
        capped_sum_le_card_mul hs
  _ ≤ n * cap := by
        have hcard :
            ((Finset.range n).image (· + m)).card ≤ n := by
          calc ((Finset.range n).image (· + m)).card
              ≤ (Finset.range n).card :=
                Finset.card_image_le
          _ = n := Finset.card_range n
        have h' :
            (((Finset.range n).image (· + m)).card : ℝ)
              ≤ n := by exact_mod_cast hcard
        nlinarith

/-- Package: shifted-window sum bound. -/
theorem shift_package {fee0 q cap : ℝ} {n m : ℕ}
    (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ (Finset.range n).image (· + m),
      fee0 * q ^ k ≤ cap) :
    ∑ k ∈ (Finset.range n).image (· + m),
      fee0 * q ^ k ≤ n * cap :=
  capped_shift_window_sum_le hcap hs

end CollatzConjecture.LocalFinitenessShiftCore
