import Mathlib

/-! Fc012PairIdentities stage1 prep DO-NOT-SUBMIT queue>25 gate.
Exact pair identities for lean-0f0d6887cae1 (thinking-k fc012).
Scaled DEAC/ACDE slopes+intercepts at i=s and i=s+2 in U,V,w
(run53 script audit/verify_thinking_k_run53_finite_rate.py).
Paper definitions NOT yet tied to E_peak in Lean; stage1 algebra only. -/

namespace Fc012PairIdentities

/-- Pair bound F_s at i=s. -/
theorem pairF_s (U V w : ℝ) (hV : V ≠ 0)
    (hD : 5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1 ≠ 0)
    (hS : ((2 * U - 1) / 4 - 2 * U * w + w - (1 - 4 * w) / V)
      - (-(6 * U + 1) / 4 + 3 * U * w + 1) ≠ 0) :
    (((2 * U - 1) / 4 - 2 * U * w + w - (1 - 4 * w) / V)
        * (3 / 2 + 6 * U * w - 3 / V)
      - (-(6 * U + 1) / 4 + 3 * U * w + 1)
        * (-1 / 2 - 1 / V + 2 * w + 4 * w / V))
      / (((2 * U - 1) / 4 - 2 * U * w + w - (1 - 4 * w) / V)
        - (-(6 * U + 1) / 4 + 3 * U * w + 1))
      = 3 * (4 * w - 1) * (U * V - 1) * (U * V * w - 1)
        / (V * (5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1)) := by
  have hS' : ((2 * U - 1) / 4 - 2 * U * w + w - (1 - 4 * w) / V)
        - (-(6 * U + 1) / 4 + 3 * U * w + 1)
      = -(5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1) / V := by
    field_simp
    ring
  rw [hS']
  field_simp
  ring

/-- Pair bound F_r at i=s+2, w-independent. -/
theorem pairF_r (U V w : ℝ) (hV : V ≠ 0)
    (hD : 8 * U * V - 9 * V - 4 ≠ 0)
    (hS : ((2 * U - 1) / 4 - 2 * U * w + 9 / 4 * w - (1 - w) / V)
      - (-3 * U / 2 + 2) ≠ 0) :
    (((2 * U - 1) / 4 - 2 * U * w + 9 / 4 * w - (1 - w) / V)
        * (4 - 3 / V)
      - (-3 * U / 2 + 2)
        * (-1 / 2 - 1 / V + 9 / 2 * w - 2 * w / V))
      / (((2 * U - 1) / 4 - 2 * U * w + 9 / 4 * w - (1 - w) / V)
        - (-3 * U / 2 + 2))
      = (5 * V - 12) * (U * V - 1) / (V * (8 * U * V - 9 * V - 4)) := by
  have hS' : ((2 * U - 1) / 4 - 2 * U * w + 9 / 4 * w - (1 - w) / V)
        - (-3 * U / 2 + 2)
      = (1 - w) * (8 * U * V - 9 * V - 4) / (4 * V) := by
    field_simp
    ring
  have hw1 : (1 - w) ≠ 0 := by
    intro hw
    apply hS
    rw [hS', hw]
    simp
  rw [hS']
  field_simp
  ring

end Fc012PairIdentities
