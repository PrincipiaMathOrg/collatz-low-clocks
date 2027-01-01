import Mathlib
import Collatz.Community.Ledger.SharpFourPhaseOrders
import Collatz.Community.Ledger.SharpFourPhaseShift2Ids

/- [lean-i] BACKUP do-not-submit until SharpFourPhaseShift2Ids landed.
Q(B) 4-phase e>=2 endpoint assembly (lean-a1ad7c370e95): each
rotation diff vs ACDE(s-2) is affine in X, so nonnegativity on
0 <= X <= 1 follows from the two endpoint values. Endpoint
inequalities themselves are hypotheses here (they need the sharp
t = 2^-e coupling below, not just V >= 9/4, V*Y <= 9/64, c >= 1/2).
Abstract only; optimality/Q(B)/Collatz NOT established. -/

namespace SharpFourPhaseOrders

theorem affine_nonneg_of_endpoints (P Q X : ℝ) (hX0 : 0 ≤ X)
    (hX : X ≤ 1) (h0 : 0 ≤ Q) (h1 : 0 ≤ P + Q) :
    0 ≤ X * P + Q := by
  have hid : X * P + Q = (1 - X) * Q + X * (P + Q) := by ring
  rw [hid]
  exact add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg hX0 h1)

theorem deac_le_acde_shift2_of_endpoints (X Y U V c : ℝ)
    (hX0 : 0 ≤ X) (hX : X ≤ 1)
    (h0 : 0 ≤ -(36 * U * V * Y * c + 72 * U * V * Y - 18 * U * V * c
            + 4 * V * c + 8 * V - 9 * Y * c - 18 * Y + 9 * c - 18) / 9)
    (h1 : 0 ≤ (-Y * (U * V * c - 2 * U * V - V * c - 2 * V + 4))
        + -(36 * U * V * Y * c + 72 * U * V * Y - 18 * U * V * c
            + 4 * V * c + 8 * V - 9 * Y * c - 18 * Y + 9 * c - 18) / 9) :
    aff Y c (aff X (-2) (aff V 2 (aff U (-c) 0))) ≤
      acde (X / 4) (4 * Y) (9 * U / 4) (4 * V / 9) c := by
  have h := deac_shift2_diff X Y U V c
  have hnn := affine_nonneg_of_endpoints
    (-Y * (U * V * c - 2 * U * V - V * c - 2 * V + 4))
    (-(36 * U * V * Y * c + 72 * U * V * Y - 18 * U * V * c
            + 4 * V * c + 8 * V - 9 * Y * c - 18 * Y + 9 * c - 18) / 9)
    X hX0 hX h0 h1
  linarith

theorem eacd_le_acde_shift2_of_endpoints (X Y U V c : ℝ)
    (hX0 : 0 ≤ X) (hX : X ≤ 1)
    (h0 : 0 ≤ -(36 * U * V * Y * c + 72 * U * V * Y - 18 * U * V * c
            - 9 * U * Y * c - 18 * U * Y + 18 * U * c
            + 4 * V * c + 8 * V - 9 * c - 18) / 9)
    (h1 : 0 ≤ (4 * U * Y * (V - 1))
        + -(36 * U * V * Y * c + 72 * U * V * Y - 18 * U * V * c
            - 9 * U * Y * c - 18 * U * Y + 18 * U * c
            + 4 * V * c + 8 * V - 9 * c - 18) / 9) :
    aff U (-c) (aff Y c (aff X (-2) (aff V 2 0))) ≤
      acde (X / 4) (4 * Y) (9 * U / 4) (4 * V / 9) c := by
  have h := eacd_shift2_diff X Y U V c
  have hnn := affine_nonneg_of_endpoints (4 * U * Y * (V - 1))
    (-(36 * U * V * Y * c + 72 * U * V * Y - 18 * U * V * c
            - 9 * U * Y * c - 18 * U * Y + 18 * U * c
            + 4 * V * c + 8 * V - 9 * c - 18) / 9)
    X hX0 hX h0 h1
  linarith

theorem ecda_le_acde_shift2_of_endpoints (X Y U V c : ℝ)
    (hX0 : 0 ≤ X) (hX : X ≤ 1)
    (h0 : 0 ≤ -2 * (18 * U * V * Y * c + 36 * U * V * Y - 9 * U * V * c
            + 2 * V * c + 4 * V - 18) / 9)
    (h1 : 0 ≤ (4 * U * V * Y + U * Y * c - 2 * U * Y - 2 * U * c + c - 2)
        + -2 * (18 * U * V * Y * c + 36 * U * V * Y - 9 * U * V * c
            + 2 * V * c + 4 * V - 18) / 9) :
    aff X (-2) (aff U (-c) (aff Y c (aff V 2 0))) ≤
      acde (X / 4) (4 * Y) (9 * U / 4) (4 * V / 9) c := by
  have h := ecda_shift2_diff X Y U V c
  have hnn := affine_nonneg_of_endpoints
    (4 * U * V * Y + U * Y * c - 2 * U * Y - 2 * U * c + c - 2)
    (-2 * (18 * U * V * Y * c + 36 * U * V * Y - 9 * U * V * c
            + 2 * V * c + 4 * V - 18) / 9)
    X hX0 hX h0 h1
  linarith

/-- Sharp coupling: c >= (2/3)(1 - X*t) with X = 2^-a, t = 2^-e. -/
theorem sharp_coupling (X t c : ℝ)
    (hc : (2 / 3) * (1 - X * t) ≤ c) : 2 - 2 * X * t ≤ 3 * c := by
  linarith

theorem sharp_coupling_e1 (X c : ℝ)
    (hc : (2 / 3) * (1 - X * (1 / 2)) ≤ c) : 2 ≤ 3 * c + X := by
  linarith

theorem sharp_half_of_small (X t c : ℝ) (hXt : X * t ≤ 1 / 4)
    (hc : (2 / 3) * (1 - X * t) ≤ c) : 1 / 2 ≤ c := by
  linarith

end SharpFourPhaseOrders
