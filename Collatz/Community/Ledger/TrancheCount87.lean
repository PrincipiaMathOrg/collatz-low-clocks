import Collatz.Community.Ledger.TrancheCount

/-! Both-arm tranche count C(8,7) = 5583 via the `TrancheCount` template
(balanced `countK` over `[0, 2^15)`, `decide +kernel`, no `native_decide`).
Finite certificate only. -/

namespace TrancheCount87

open TrancheCount

theorem count_8_7 :
    countK 19683 (fun x => cheapB2 8 7 x && cheapB2 8 7 ((9 * x + 8) % 19683)) 15 0
      = 5583 := by decide +kernel

/-- `#{x < 3^9 : Cheap 8 7 x ∧ Cheap 8 7 ((9x+8) % 3^9)} = 5583` (Bool mirror). -/
theorem count_8_7_filter :
    ((List.range 19683).filter
      (fun x => cheapB2 8 7 x && cheapB2 8 7 ((9 * x + 8) % 19683))).length
      = 5583 := by
  have h := countK_eq_filter_range 19683
    (fun x => cheapB2 8 7 x && cheapB2 8 7 ((9 * x + 8) % 19683)) 15 0
  simp only [Nat.zero_add] at h
  rw [count_8_7, filter_range_guard _ (by omega : 19683 ≤ 2 ^ 15)] at h
  exact h.symm

end TrancheCount87
