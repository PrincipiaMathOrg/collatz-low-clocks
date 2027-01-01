import Collatz.Community.Ledger.GapCutoffCore

namespace GapCutoffGapCore

/-- Next staged slice, Gap cutoff (lean-057bb53570ac):
exponent gap arithmetic. Count exponent
`2008 * 24600 + 23369 * j` at `j = 0` is `49396800`;
`38 + j` horizon exceeds `j`; c numerator 341801
exceeds denominator 200000 by 141801. F_L, odd slopes,
physical persistence, integer inequalities, terminal
bound and Source.gap identification unproved; neither
open step discharged, Collatz not proved. -/
theorem exponent_zero : 2008 * 24600 + 23369 * 0 = 49396800 := by
  norm_num

theorem c_gap : 341801 - 200000 = 141801 ∧ 200000 < 341801 := by
  norm_num

theorem horizon_gt (j : Nat) : j < 38 + j := by omega

theorem package (j : Nat) :
    2008 * 24600 + 23369 * 0 = 49396800 ∧ j < 38 + j :=
  ⟨exponent_zero, horizon_gt j⟩

end GapCutoffGapCore
