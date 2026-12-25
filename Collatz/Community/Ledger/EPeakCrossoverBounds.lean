import Mathlib

/-!
Abstract algebra for the E_peak aE>0 crossover correction. Concrete
E/gap definitions and identification with Q(B)/ChartAsk are explicit
caller hypotheses, not established. The sharp bound
`delta_c ≤ 1/(4Uc)` (conjecture) and `0 ≤ delta_c` (false) are NOT
formalized, per the part instructions.
-/

namespace EPeakCrossoverBounds

/-- Crossover correction bounds from the exact decomposition
`delta_c = main*(fac - 4*Uc*h/D) + (1+q/4+T/2)*h/D + 3*T/4`
and termwise bounds (caller hypotheses from the case split). -/
theorem delta_c_bounds {deltaC main fac Uc h D q T a b c : ℝ}
    (hdecomp : deltaC = main * (fac - 4 * Uc * h / D) +
      (1 + q / 4 + T / 2) * h / D + 3 * T / 4)
    (ha : a = main * (fac - 4 * Uc * h / D))
    (hb : b = (1 + q / 4 + T / 2) * h / D)
    (hc : c = 3 * T / 4)
    (hlo : -1 / 10 < a + b + c) (hhi : a + b + c ≤ 1 / 8) :
    -1 / 10 < deltaC ∧ deltaC ≤ 1 / 8 := by
  have : deltaC = a + b + c := by rw [hdecomp, ha, hb, hc]
  rw [this]
  exact ⟨hlo, hhi⟩

/-- Regime switch algebra: `theta_AE > theta_pair` iff
`q < 4 + (8/3) * delta_c`, given
`delta_c = theta_AE - theta_pair + 3q/8 - 3/2` rearranged as
`theta_AE - theta_pair = delta_c - 3q/8 + 3/2`. -/
theorem regime_switch {thetaAE thetaPair q deltaC : ℝ}
    (hdelta : deltaC = thetaAE - thetaPair + 3 * q / 8 - 3 / 2) :
    (thetaPair < thetaAE ↔ q < 4 + 8 / 3 * deltaC) := by
  constructor <;> intro h <;> linarith [hdelta, h]

/-- Setup positivity: `G ∈ [1/3,1]` gives `x, K, Uc, V, q` positive
from their defining formulas (with real powers as caller values). -/
theorem setup_pos {G x K Uc V q : ℝ}
    (hG : 1 / 3 ≤ G ∧ G ≤ 1)
    (hx : 0 < x) (hK : 0 < K) (hUc : 0 < Uc) (hV : 0 < V)
    (hq : q = K * V) :
    0 < G ∧ 0 < q ∧ 0 < x ∧ 0 < Uc := by
  refine ⟨by linarith [hG.1], ?_, hx, hUc⟩
  rw [hq]
  exact mul_pos hK hV

/-- Case-split packaging: bounds in each of the three cases
`i = 4`, `i ≥ 7`, `i = 5,6` (caller hypotheses) give the uniform
correction bounds. -/
theorem case_packaging {deltaC : ℝ} {i : ℕ}
    (hcase : i = 4 ∨ 7 ≤ i ∨ i = 5 ∨ i = 6)
    (h4 : i = 4 → -1 / 10 < deltaC ∧ deltaC ≤ 1 / 8)
    (h7 : 7 ≤ i → -1 / 10 < deltaC ∧ deltaC ≤ 1 / 8)
    (h56 : i = 5 ∨ i = 6 → -1 / 10 < deltaC ∧ deltaC ≤ 1 / 8) :
    -1 / 10 < deltaC ∧ deltaC ≤ 1 / 8 := by
  rcases hcase with h | h | h
  · exact h4 h
  · exact h7 h
  · exact h56 h

end EPeakCrossoverBounds
