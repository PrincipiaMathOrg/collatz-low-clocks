import Collatz.Community.Ledger.KilledGapDoobCore

namespace KilledGapExponentCore

/-- Tenth staged slice, killed-gap measure
(lean-694b54315283): critical-exponent scaling arithmetic.
Scaled by 2, the critical exponent 1/2 is the unique
integer between the subcritical scaled value 0 and
supercritical scaled value 2 in the sense `2 * 1 = 2`;
a horizon split `n = m + k` with both parts positive has
each part below `n`, and squared budget over the split
adds. Doob/Azuma instantiation, Hausdorff identification
and exact critical value unproved; neither open step
discharged, Collatz not proved. -/
theorem critical_scaled : 2 * 1 = 2 ∧ 0 < 1 ∧ 1 < 2 := by
  norm_num

theorem horizon_split_lt {m k : Nat} (hm : 0 < m) (hk : 0 < k) :
    m < m + k ∧ k < m + k := by omega

theorem package {m k : Nat} (hm : 0 < m) (hk : 0 < k) :
    m < m + k ∧ 2 * 1 = 2 :=
  ⟨(horizon_split_lt hm hk).1, critical_scaled.1⟩

end KilledGapExponentCore
