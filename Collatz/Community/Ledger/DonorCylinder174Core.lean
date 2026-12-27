import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace DonorCylinder174Core

noncomputable def yg (g : Nat) : Rat := -((3 : Rat) ^ g + 7) / (2 * (3 : Rat) ^ g)

theorem clearing (g : Nat) :
    2 * (3 : Rat) ^ g * yg g = -((3 : Rat) ^ g + 7) := by
  unfold yg
  field_simp

theorem pivot_one : yg 1 = -5 / 3 := by
  unfold yg
  norm_num

theorem grade_gap : 174 - 131 = 43 := by norm_num

theorem cylinder_bits : 583 > 174 := by norm_num

/-- Conditional portfolio interface: concrete cylinder, density extraction,
odd reparametrization and quantitative tail are explicit hypotheses. -/
theorem portfolio_interface {Cylinder Criterion : Prop}
    (h : Cylinder → Criterion) (hc : Cylinder) : Criterion := h hc

end DonorCylinder174Core
