import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace Gate16ShieldCore

def header (t : Nat) : Nat := 45426610 + 30233088 * t

theorem header_even (t : Nat) : Even (header t) := by
  unfold header; use 22713305 + 15116544 * t; ring

theorem exc0 : header 0 = 45426610 := by norm_num [header]
theorem exc52 : header 52 = 1617547186 := by norm_num [header]
theorem exc2810 : header 2810 = 85000403890 := by norm_num [header]

theorem row1_period (n : Nat) : 108 + 108 * (n + 1) = (108 + 108 * n) + 108 := by ring
theorem row2_period (n : Nat) : 244 + 192 * (n + 1) = (244 + 192 * n) + 192 := by ring

/-- Conditional Shield interface: CheapSix union / cylinders /
unmarkedness are explicit hypotheses, not established here. -/
theorem shield_interface {Shield Union : Prop}
    (h : Union → Shield) (hu : Union) : Shield := h hu

end Gate16ShieldCore
