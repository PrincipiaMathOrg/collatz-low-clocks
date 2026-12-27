import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace Owner1156DeletionCore

def parent (z : Nat) : Nat := 1524834053938 + 3522410053632 * z

theorem parent_mod288 (z : Nat) : parent z % 288 = 82 := by
  unfold parent; omega
theorem parent_mod576 (z : Nat) : parent z % 576 = 370 := by
  unfold parent; omega
theorem parent_even (z : Nat) : Even (parent z) := by
  unfold parent; use 762417026969 + 1761205026816 * z; ring

/-- Conditional Paid/Crossed interface: rows/receipts/contacts are
explicit hypotheses, not established here. -/
theorem paid_interface {NotMark Receipts : Prop}
    (h : Receipts → NotMark) (hr : Receipts) : NotMark := h hr

end Owner1156DeletionCore
