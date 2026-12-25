import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace NineDigitsAllowanceCore

def X (k : Nat) : Nat := 244 + 576 * k

theorem X_mod576 (k : Nat) : X k % 576 = 244 := by unfold X; omega
theorem W_factor : 81 * 57 = 4617 := by norm_num
theorem remaining_count : 25164 - 24397 = 767 := by norm_num

/-- Ordinary height-three helpers H < X are within the 57X allowance
(for positive X). -/
theorem affordable_of_lt {H k : Nat} (h : H < X k) : H < 57 * X k := by
  have hX : 0 < X k := by unfold X; omega
  omega

/-- Conditional purchase interface: reversal table / menu / checker
are explicit hypotheses, not established here. -/
theorem purchase_interface {Purchase Menu : Prop}
    (h : Menu → Purchase) (hm : Menu) : Purchase := h hm

end NineDigitsAllowanceCore
