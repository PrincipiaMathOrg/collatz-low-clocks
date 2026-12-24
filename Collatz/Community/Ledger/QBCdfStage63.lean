import Mathlib

/- [lean-b] lean-bc542e5fa252 stage63 abstract core (DRAFT, gated;
   do not submit manually).
   Density factor fortyeighth point value and reflection equality.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage63

theorem density_factor_fortyeighth (a b : ℝ) (h : a < b) :
    1 / ((47 * a + b) / 48 - a) + 1 / (b - (47 * a + b) / 48)
      = 2304 / (47 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (47 * a + b) / 48 - a = (b - a) / 48 := by ring
  have e2 : b - (47 * a + b) / 48 = 47 * (b - a) / 48 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_fortyeighth_eq_reflect (a b : ℝ) (h : a < b) :
    1 / ((47 * a + b) / 48 - a) + 1 / (b - (47 * a + b) / 48)
      = 1 / ((a + 47 * b) / 48 - a) + 1 / (b - (a + 47 * b) / 48) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (47 * a + b) / 48 - a = (b - a) / 48 := by ring
  have e2 : b - (47 * a + b) / 48 = 47 * (b - a) / 48 := by ring
  have e3 : (a + 47 * b) / 48 - a = 47 * (b - a) / 48 := by ring
  have e4 : b - (a + 47 * b) / 48 = (b - a) / 48 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage63
