import Collatz.Community.Ledger.TrancheCount

/-! Both-arm tranche count C(8,6) = 2785 via the `TrancheCount` template
(balanced `countK` over `[0, 2^15)`, `decide +kernel`, no `native_decide`).
Finite certificate only. -/

namespace TrancheCount86

open TrancheCount

theorem count_8_6 :
    countK 19683 (fun x => cheapB2 8 6 x && cheapB2 8 6 ((9 * x + 8) % 19683)) 15 0
      = 2785 := by decide +kernel

/-- `#{x < 3^9 : Cheap 8 6 x ∧ Cheap 8 6 ((9x+8) % 3^9)} = 2785` (Bool mirror). -/
theorem count_8_6_filter :
    ((List.range 19683).filter
      (fun x => cheapB2 8 6 x && cheapB2 8 6 ((9 * x + 8) % 19683))).length
      = 2785 := by
  have h := countK_eq_filter_range 19683
    (fun x => cheapB2 8 6 x && cheapB2 8 6 ((9 * x + 8) % 19683)) 15 0
  simp only [Nat.zero_add] at h
  rw [count_8_6, filter_range_guard _ (by omega : 19683 ≤ 2 ^ 15)] at h
  exact h.symm

end TrancheCount86
