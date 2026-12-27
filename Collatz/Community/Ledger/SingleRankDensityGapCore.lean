import Collatz.Community.Ledger.SingleRankDensityCore

namespace SingleRankDensityGapCore

/-- Next staged slice, single-rank density
(lean-325dcc038c29), critic-parked bypass disclosed:
pointwise arithmetic only, no density claim. Scaled
6.630370% is 6630370 per 100000000, below the initial
10% bound 10000000; exponents 58 and 21 sum to 79;
inclusion split bounds each class. Source definitions,
inclusion and census unproved; neither open step
discharged, Collatz not proved. -/
theorem scaled_bounds : 6630370 < 10000000 ∧
    58 + 21 = 79 ∧ 58 - 21 = 37 := by norm_num

theorem inclusion_split {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem package {a b n : Nat} (h : a + b = n) :
    6630370 < 10000000 ∧ a ≤ n :=
  ⟨scaled_bounds.1, (inclusion_split h).1⟩

end SingleRankDensityGapCore
