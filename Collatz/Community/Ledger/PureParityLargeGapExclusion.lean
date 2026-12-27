import Collatz.Community.Ledger.PureParityGap18Cell
import Collatz.Community.Ledger.PureParityGap24Cell
import Collatz.Community.Ledger.PureParityMiddleGapCell
import Collatz.Community.Ledger.PureParityHighGapCell

namespace CollatzConjecture.PureParityLargeGapExclusion
open Function

/-- All nine normalized lower-arm cells through original cap 84, including
each earlier common post-exit clock by persistence of equality. -/
theorem lower (t gap clock : ℕ) (least : 18 ≤ gap) (greatest : gap ≤ 66)
    (divisible : gap % 6 = 0) (budget : clock ≤ gap+18) :
    shortcutStep^[clock] (3^(808+66*t)-1) ≠
      shortcutStep^[clock] (3^(808+66*t-gap)-1) := by
  intro meet
  have reject : shortcutStep^[gap+18] (3^(808+66*t)-1) ≠
      shortcutStep^[gap+18] (3^(808+66*t-gap)-1) := by
    have values : gap=18 ∨ gap=24 ∨ gap=30 ∨ gap=36 ∨ gap=42 ∨
        gap=48 ∨ gap=54 ∨ gap=60 ∨ gap=66 := by omega
    rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show 808+66*t-18=790+66*t by omega]
      exact PureParityGap18Cell.gap18 t
    · rw [show 808+66*t-24=784+66*t by omega]
      exact PureParityGap24Cell.gap24 t
    · rw [show 808+66*t-30=778+66*t by omega]
      exact PureParityMiddleGapCell.gap30 t
    · rw [show 808+66*t-36=772+66*t by omega]
      exact PureParityMiddleGapCell.gap36 t
    · rw [show 808+66*t-42=766+66*t by omega]
      exact PureParityMiddleGapCell.gap42 t
    · rw [show 808+66*t-48=760+66*t by omega]
      exact PureParityHighGapCell.gap48 t
    · rw [show 808+66*t-54=754+66*t by omega]
      exact PureParityHighGapCell.gap54 t
    · rw [show 808+66*t-60=748+66*t by omega]
      exact PureParityHighGapCell.gap60 t
    · rw [show 808+66*t-66=742+66*t by omega]
      exact PureParityHighGapCell.gap66 t
  apply reject
  rw [show gap+18=(gap+18-clock)+clock by omega, iterate_add_apply,
    iterate_add_apply, meet]

#print axioms lower
end CollatzConjecture.PureParityLargeGapExclusion
