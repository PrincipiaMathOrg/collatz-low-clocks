import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace OldOwnerReceiptsCore

theorem receipts_total : 24 + 32 = 56 := by norm_num

theorem new_lt_prior : 24 < 32 := by norm_num

theorem node_even : 1156 % 2 = 0 := by norm_num

/-- Conditional Remaining interface: no_callback, Extra audit, address and
callback projection are explicit hypotheses. -/
theorem remaining_interface {Receipts Remaining : Prop}
    (h : Receipts → Remaining) (hr : Receipts) : Remaining := h hr

end OldOwnerReceiptsCore
