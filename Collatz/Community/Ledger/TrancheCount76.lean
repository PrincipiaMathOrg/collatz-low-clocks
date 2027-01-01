import Collatz.Community.Ledger.TrancheCount

/-! Both-arm tranche count C(7,6) = 1672 via the `TrancheCount` template
(balanced `countK` over `[0, 2^13)`, `decide +kernel`, no `native_decide`).
Finite certificate only. -/

namespace TrancheCount76

open TrancheCount

theorem count_7_6 :
    countK 6561 (fun x => cheapB2 7 6 x && cheapB2 7 6 ((9 * x + 8) % 6561)) 13 0
      = 1672 := by decide +kernel

/-- `#{x < 3^8 : Cheap 7 6 x ∧ Cheap 7 6 ((9x+8) % 3^8)} = 1672` (Bool mirror). -/
theorem count_7_6_filter :
    ((List.range 6561).filter
      (fun x => cheapB2 7 6 x && cheapB2 7 6 ((9 * x + 8) % 6561))).length
      = 1672 := by
  have h := countK_eq_filter_range 6561
    (fun x => cheapB2 7 6 x && cheapB2 7 6 ((9 * x + 8) % 6561)) 13 0
  simp only [Nat.zero_add] at h
  rw [count_7_6, filter_range_guard _ (by omega : 6561 ≤ 2 ^ 13)] at h
  exact h.symm

end TrancheCount76
