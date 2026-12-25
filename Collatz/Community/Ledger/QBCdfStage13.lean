import Mathlib

/- [lean-b] lean-bc542e5fa252 stage13 abstract core (DRAFT, gated
   behind chain0100; do not submit manually).
   Density factor symmetry about midpoint and midpoint value.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage13

theorem density_factor_symm (a b y : ℝ) :
    1 / ((a + b - y) - a) + 1 / (b - (a + b - y))
      = 1 / (y - a) + 1 / (b - y) := by
  have e1 : (a + b - y) - a = b - y := by ring
  have e2 : b - (a + b - y) = y - a := by ring
  rw [e1, e2, add_comm]

theorem density_factor_midpoint (a b : ℝ) (hab : a < b) :
    1 / ((a + b) / 2 - a) + 1 / (b - (a + b) / 2) = 4 / (b - a) := by
  have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
  have e1 : (a + b) / 2 - a = (b - a) / 2 := by ring
  have e2 : b - (a + b) / 2 = (b - a) / 2 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_pos (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    0 < 1 / (y - a) + 1 / (b - y) := by
  have hu : (0 : ℝ) < y - a := sub_pos.mpr h1
  have hv : (0 : ℝ) < b - y := sub_pos.mpr h2
  positivity

end QBCdfStage13
