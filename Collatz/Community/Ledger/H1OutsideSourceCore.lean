import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace H1OutsideSourceCore

def chart (k : Nat) : Nat := 2977426 + 7077888 * k
def owner (k : Nat) : Nat := 1674802 + 3981312 * k

theorem chart_mod (k : Nat) : chart k % 24576 = 3730 := by
  unfold chart; omega

theorem owner_mod576 (k : Nat) : owner k % 576 = 370 := by
  unfold owner; omega

theorem h_residue : 10338 % 24576 = 10338 := by norm_num

/-- Conditional interface: unique owner / Foot separation / Keep
contradiction are explicit hypotheses, not established here. -/
theorem not_source_interface {NotSource Registry : Prop}
    (h : Registry → NotSource) (hr : Registry) : NotSource := h hr

end H1OutsideSourceCore
