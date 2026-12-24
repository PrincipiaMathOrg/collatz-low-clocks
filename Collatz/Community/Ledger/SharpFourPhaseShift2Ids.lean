import Mathlib
import Collatz.Community.Ledger.SharpFourPhaseOrders

/- [lean-i] BACKUP do-not-submit until SharpFourPhaseOrders landed.
Q(B) 4-phase e>=2 rotation diff identities vs ACDE(s-2)
(lean-a1ad7c370e95): each diff affine in X, coeff/const exact.
Abstract identities only; endpoint inequalities and optimality
NOT established here. -/

namespace SharpFourPhaseOrders

theorem deac_shift2_diff (X Y U V c : ℝ) :
    acde (X / 4) (4 * Y) (9 * U / 4) (4 * V / 9) c -
        aff Y c (aff X (-2) (aff V 2 (aff U (-c) 0))) =
      X * (-Y * (U * V * c - 2 * U * V - V * c - 2 * V + 4))
        - (36 * U * V * Y * c + 72 * U * V * Y - 18 * U * V * c
            + 4 * V * c + 8 * V - 9 * Y * c - 18 * Y + 9 * c - 18) / 9 := by
  rw [acde_shift2_formula, deac_formula]
  ring

theorem eacd_shift2_diff (X Y U V c : ℝ) :
    acde (X / 4) (4 * Y) (9 * U / 4) (4 * V / 9) c -
        aff U (-c) (aff Y c (aff X (-2) (aff V 2 0))) =
      X * (4 * U * Y * (V - 1))
        - (36 * U * V * Y * c + 72 * U * V * Y - 18 * U * V * c
            - 9 * U * Y * c - 18 * U * Y + 18 * U * c
            + 4 * V * c + 8 * V - 9 * c - 18) / 9 := by
  rw [acde_shift2_formula, eacd_formula]
  ring

theorem ecda_shift2_diff (X Y U V c : ℝ) :
    acde (X / 4) (4 * Y) (9 * U / 4) (4 * V / 9) c -
        aff X (-2) (aff U (-c) (aff Y c (aff V 2 0))) =
      X * (4 * U * V * Y + U * Y * c - 2 * U * Y - 2 * U * c + c - 2)
        - 2 * (18 * U * V * Y * c + 36 * U * V * Y - 9 * U * V * c
            + 2 * V * c + 4 * V - 18) / 9 := by
  rw [acde_shift2_formula, ecda_formula]
  ring

end SharpFourPhaseOrders
