import Mathlib
import Collatz.Community.Ledger.ParityVectorCount

/-! # Counting the residues with coefficient descent

The residues `n < 2^k` whose `k`-step slope is below `2^k` (the classes covered by
`CoefficientDescent.descent_of_large`) number exactly `∑_{e ≤ k, 3^e < 2^k} C(k, e)`
(`card_slope_lt`), by `ParityVectorCount.card_odd_count`.  For `k = 5` this is `26` of `32`. -/

namespace CollatzConjecture.DescentResidueCount


open CollatzConjecture ParityVectorBijection ParityVectorCount Finset

theorem card_slope_lt (k : ℕ) :
    ((range (2 ^ k)).filter (fun n => shortcutSlope k n < 2 ^ k)).card =
      ∑ e ∈ (range (k + 1)).filter (fun e => 3 ^ e < 2 ^ k), k.choose e := by
  rw [card_eq_sum_card_fiberwise (f := fun n => ∑ i ∈ range k, shortcutStep^[i] n % 2)
    (t := (range (k + 1)).filter (fun e => 3 ^ e < 2 ^ k))]
  · apply sum_congr rfl
    intro e he
    rw [mem_filter] at he
    rw [← card_odd_count k e, filter_filter]
    congr 1
    apply filter_congr
    intro n _
    rw [slope_eq_three_pow_sum]
    constructor
    · exact fun h => h.2
    · intro h
      rw [h]
      exact ⟨he.2, rfl⟩
  · intro n hn
    rw [mem_coe, mem_filter] at hn
    rw [mem_coe, mem_filter, mem_range]
    refine ⟨?_, by rw [← slope_eq_three_pow_sum]; exact hn.2⟩
    have := sum_le_card_nsmul (range k) (fun i => shortcutStep^[i] n % 2) 1
      (fun i _ => Nat.le_of_lt_succ (Nat.mod_lt _ two_pos))
    simp only [card_range, smul_eq_mul, mul_one] at this
    exact Nat.lt_succ_of_le this

example : ((range (2 ^ 5)).filter (fun n => shortcutSlope 5 n < 2 ^ 5)).card = 26 := by
  rw [card_slope_lt]
  decide

end CollatzConjecture.DescentResidueCount
