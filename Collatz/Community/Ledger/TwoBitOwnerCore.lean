import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace TwoBitOwnerCore

theorem two_bit_classes : 2 ^ 2 = 4 := by norm_num

theorem purchases_positive : 4739 > 0 := by norm_num

theorem purchases_mod4 : 4739 % 4 = 3 := by norm_num

/-- Conditional Source-exclusion interface: owner tables and terminal/Foot
exclusions are explicit hypotheses. -/
theorem source_interface {Tables NotSource : Prop}
    (h : Tables → NotSource) (ht : Tables) : NotSource := h ht

end TwoBitOwnerCore
