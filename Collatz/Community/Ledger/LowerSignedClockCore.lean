import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace LowerSignedClockCore

theorem chart_base : 112 + 729 * 8720 = 97 * 65536 := by norm_num

theorem chart_class (t : Nat) :
    (112 + 729 * (8720 + 65536 * t)) % 65536 = 0 := by
  have h : 112 + 729 * (8720 + 65536 * t)
      = 65536 * (97 + 729 * t) := by ring
  omega

theorem chart_dvd (t : Nat) : 65536 ∣ 112 + 729 * (8720 + 65536 * t) := by
  use 97 + 729 * t
  ring

theorem receipt_counts : 1321 - 894 = 427 := by norm_num

theorem cuts_distinct : 25 ≠ 17 := by norm_num

/-- Conditional comparator interface: NativeLowerClock shield/locates/paid,
the finite receipt and three-sign intersection are explicit hypotheses. -/
theorem comparator_interface {Supports Comparator : Prop}
    (h : Supports → Comparator) (hs : Supports) : Comparator := h hs

end LowerSignedClockCore
