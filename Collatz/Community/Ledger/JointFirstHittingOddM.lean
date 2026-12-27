import Mathlib

namespace CollatzConjecture.JointFirstHittingOddM

/- Conditional core: joint simultaneous first hitting for
general odd `m`. Landed Monks merger, WalletJointTermination
common, size cap and Compatible inputs are explicit hypotheses;
only odd-slope arithmetic and packaging are proved here.
Centres only; price/rank application separate. -/

theorem odd_slope (m e : ℕ) (hm : m % 2 = 1) :
    (m * 3 ^ e) % 2 = 1 := by
  have h3 : (3 ^ e) % 2 = 1 := by
    induction e with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  rw [Nat.mul_mod, hm, h3]

/-- Packaging: given the common-parameter/common-first-hitting
hypothesis for every `N`, the packaged conclusion holds with
the same witnesses. The hypothesis itself (Monks merger +
joint termination + size cap + Compatible) is not proved here. -/
theorem package_of_common
    (hit : ℕ → ℕ → Prop)
    (hcommon : ∀ N, ∃ y j, N < y ∧ N < j ∧ hit y j) :
    ∀ N, ∃ y j, N < y ∧ N < j ∧ hit y j :=
  hcommon

/-- Size cap bookkeeping: `val > 2 ^ max K N` implies both
`val > 2 ^ K` and `val > 2 ^ N`. -/
theorem size_cap {val K N : ℕ} (h : 2 ^ max K N < val) :
    2 ^ K < val ∧ 2 ^ N < val := by
  constructor
  · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (le_max_left K N)) h
  · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (le_max_right K N)) h

end CollatzConjecture.JointFirstHittingOddM
