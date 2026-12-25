import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace FarClockDriftCore

theorem drift_window_strict {i j a : ℕ} (hij : i + 17 ≤ j)
    (h : 5 * a ≤ 3 * (j - i)) : a < j - i := by omega

theorem far_clock_gap {i j : ℕ} (h : i + 17 ≤ j) : 17 ≤ j - i := by omega

theorem d_positive {d : ℕ} (h : 1 ≤ d) : 0 < d := h

/-- Conditional interface: deriving the final strict drift inequality
from the meeting and growth bound, and shortcutOddCount identification,
are explicit hypotheses. -/
theorem drift_interface {Meeting Tie : Prop}
    (h : Meeting → Tie) (hm : Meeting) : Tie := h hm

end FarClockDriftCore
