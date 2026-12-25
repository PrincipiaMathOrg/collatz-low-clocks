import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace FirstTieRemainderCore

theorem weight_lt (s d : ℕ) (hd : 0 < d) : s < s + d := by omega
theorem tie_gap (s d : ℕ) : s + d - s = d := by omega
/-- Conditional interface: concrete instantiation/identification for
this staged remainder is an explicit hypothesis. -/
theorem remainder_interface {Concrete Receipt : Prop}
    (h : Concrete → Receipt) (hc : Concrete) : Receipt := h hc


end FirstTieRemainderCore
