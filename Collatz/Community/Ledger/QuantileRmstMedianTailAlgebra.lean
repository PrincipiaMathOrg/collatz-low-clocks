import Mathlib

/-! [lean-i] BACKUP do-not-submit until lean-74f603947840 taken
properly. Quantile-atom/RMST/median-tail/person-time/
interval-censoring finite survival algebra (thinking-f delegate;
audits n-b09c8de0ff/n-b94a830110/n-1a39032e91/n-0ee8dcf379/
n-ea40969df7). Exact rational finite algebra only; persistence
NOT established. -/

namespace QuantileRmstMedianTailAlgebra

/-- (1) Atom at the median: `P(T=1)=P(T=3)=1/2` gives
`F(1)=1/2`, `P(T<1)=0`, `P(T>1)=1/2`, `P(T>=1)=1`, and each of
`m=1,2,3` satisfies both median inequalities. -/
theorem quantile_atom_median :
    (if (1 : ℝ) ≤ 1 then (1 / 2 : ℝ) else 0) +
      (if (3 : ℝ) ≤ 1 then (1 / 2 : ℝ) else 0) = 1 / 2 ∧
    (if (1 : ℝ) < 1 then (1 / 2 : ℝ) else 0) +
      (if (3 : ℝ) < 1 then (1 / 2 : ℝ) else 0) = 0 ∧
    (if (1 : ℝ) > 1 then (1 / 2 : ℝ) else 0) +
      (if (3 : ℝ) > 1 then (1 / 2 : ℝ) else 0) = 1 / 2 ∧
    (if (1 : ℝ) ≥ 1 then (1 / 2 : ℝ) else 0) +
      (if (3 : ℝ) ≥ 1 then (1 / 2 : ℝ) else 0) = 1 ∧
    ((if (1 : ℝ) ≤ 1 then (1 / 2 : ℝ) else 0) +
      (if (3 : ℝ) ≤ 1 then (1 / 2 : ℝ) else 0) ≥ 1 / 2 ∧
     (if (1 : ℝ) ≥ 1 then (1 / 2 : ℝ) else 0) +
      (if (3 : ℝ) ≥ 1 then (1 / 2 : ℝ) else 0) ≥ 1 / 2) ∧
    ((if (1 : ℝ) ≤ 2 then (1 / 2 : ℝ) else 0) +
      (if (3 : ℝ) ≤ 2 then (1 / 2 : ℝ) else 0) ≥ 1 / 2 ∧
     (if (1 : ℝ) ≥ 2 then (1 / 2 : ℝ) else 0) +
      (if (3 : ℝ) ≥ 2 then (1 / 2 : ℝ) else 0) ≥ 1 / 2) ∧
    ((if (1 : ℝ) ≤ 3 then (1 / 2 : ℝ) else 0) +
      (if (3 : ℝ) ≤ 3 then (1 / 2 : ℝ) else 0) ≥ 1 / 2 ∧
     (if (1 : ℝ) ≥ 3 then (1 / 2 : ℝ) else 0) +
      (if (3 : ℝ) ≥ 3 then (1 / 2 : ℝ) else 0) ≥ 1 / 2) := by
  have h1 : (1:ℝ) ≤ 1 := by norm_num
  have h2 : ¬ (3:ℝ) ≤ 1 := by norm_num
  have h3 : ¬ (1:ℝ) < 1 := by norm_num
  have h4 : ¬ (3:ℝ) < 1 := by norm_num
  have h5 : ¬ (1:ℝ) > 1 := by norm_num
  have h6 : (3:ℝ) > 1 := by norm_num
  have h7 : (1:ℝ) ≥ 1 := by norm_num
  have h8 : (3:ℝ) ≥ 1 := by norm_num
  have h9 : (1:ℝ) ≤ 2 := by norm_num
  have h10 : ¬ (3:ℝ) ≤ 2 := by norm_num
  have h11 : ¬ (1:ℝ) ≥ 2 := by norm_num
  have h12 : (3:ℝ) ≥ 2 := by norm_num
  have h13 : (1:ℝ) ≤ 3 := by norm_num
  have h14 : (3:ℝ) ≤ 3 := by norm_num
  have h15 : ¬ (1:ℝ) ≥ 3 := by norm_num
  have h16 : (3:ℝ) ≥ 3 := by norm_num
  simp only [if_pos h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6, if_pos h7, if_pos h8, if_pos h9, if_neg h10, if_neg h11, if_pos h12, if_pos h13, if_pos h14, if_neg h15, if_pos h16]
  norm_num

/-- (2) RMST horizon dependence: `A in {1,10}` equiprobable vs
`B=3` a.s.; restricted means at horizons `2,5,10` are
`3/2 vs 2`, `3 vs 3`, `11/2 vs 3`. -/
theorem rmst_horizon :
    ((min (1 : ℝ) 2 + min 10 2) / 2 = 3 / 2 ∧ min (3 : ℝ) 2 = 2) ∧
    ((min (1 : ℝ) 5 + min 10 5) / 2 = 3 ∧ min (3 : ℝ) 5 = 3) ∧
    ((min (1 : ℝ) 10 + min 10 10) / 2 = 11 / 2 ∧ min (3 : ℝ) 10 = 3) := by
  norm_num

/-- (3) Median-vs-tail reversal: `A: 3/5@1, 2/5@100` has median
`1`, mean `203/5`, `P(T>50)=2/5`; `B: 3/5@2, 2/5@3` has median
`2`, mean `12/5`, `P(T>50)=0`. Median order reverses tail order. -/
theorem median_tail_reversal :
    (if (1 : ℝ) ≤ 1 then (3 / 5 : ℝ) else 0) +
      (if (100 : ℝ) ≤ 1 then (2 / 5 : ℝ) else 0) ≥ 1 / 2 ∧
    (3 / 5 : ℝ) * 1 + (2 / 5) * 100 = 203 / 5 ∧
    (if (1 : ℝ) > 50 then (3 / 5 : ℝ) else 0) +
      (if (100 : ℝ) > 50 then (2 / 5 : ℝ) else 0) = 2 / 5 ∧
    (if (2 : ℝ) ≤ 2 then (3 / 5 : ℝ) else 0) +
      (if (3 : ℝ) ≤ 2 then (2 / 5 : ℝ) else 0) ≥ 1 / 2 ∧
    (3 / 5 : ℝ) * 2 + (2 / 5) * 3 = 12 / 5 ∧
    (if (2 : ℝ) > 50 then (3 / 5 : ℝ) else 0) +
      (if (3 : ℝ) > 50 then (2 / 5 : ℝ) else 0) = 0 ∧
    (1 : ℝ) < 2 ∧ (2 / 5 : ℝ) > 0 ∧
    (203 / 5 : ℝ) > 12 / 5 := by
  split_ifs <;> norm_num at *

/-- (4) Person-time weighting: unweighted average of rates
`1/100, 9/10` is `91/200`, while pooled/person-time rate is
`1/11`; ratio `1001/200`. -/
theorem person_time_weighting :
    ((1 / 100 : ℝ) + 9 / 10) / 2 = 91 / 200 ∧
    ((1 : ℝ) + 9) / (100 + 10) = 1 / 11 ∧
    (100 * (1 / 100 : ℝ) + 10 * (9 / 10)) / 110 = 1 / 11 ∧
    (91 / 200 : ℝ) / (1 / 11) = 1001 / 200 := by
  norm_num

/-- (5) Interval-censoring midpoint imputation: `T: 3/4@1, 1/4@3`
has mean `3/2`, `P(T>2)=1/4`, `P(T<=2)=3/4`; midpoint value `2`
gives mean `2` and `P(2>2)=0`. -/
theorem midpoint_imputation :
    (3 / 4 : ℝ) * 1 + (1 / 4) * 3 = 3 / 2 ∧
    (if (1 : ℝ) > 2 then (3 / 4 : ℝ) else 0) +
      (if (3 : ℝ) > 2 then (1 / 4 : ℝ) else 0) = 1 / 4 ∧
    (if (1 : ℝ) ≤ 2 then (3 / 4 : ℝ) else 0) +
      (if (3 : ℝ) ≤ 2 then (1 / 4 : ℝ) else 0) = 3 / 4 ∧
    (3 / 2 : ℝ) ≠ 2 ∧ ¬ (2 : ℝ) > 2 := by
  split_ifs <;> norm_num at *

end QuantileRmstMedianTailAlgebra
