import Mathlib

/- Q(B) 4-phase optimality, next stage: exact 4-block order values
(lean-a1ad7c370e95 sharp c, thinking-e paper n-c2c89c576a,
n-e826857c3b, n-30f72b5070; lean-i assembly lane).
Abstract exact arithmetic only. Blocks A=(X,-2), C=(Y,c), D=(U,-c),
E=(V,2) as affine segments v |-> P*v + (1-P)*f, starting value 0.
Exact formulas for the local-opt orders ACDE, CDEA, DEAC, EACD, ECDA,
the CDEA factorisation ACDE-CDEA = (1-X)*B1, shifted ACDE(s-1) and
ACDE(s-2) formulas, and the CDEA slope identity. Note DEAC order is
D then E then A then C. The optimality statement itself, sequence
consolidation assembly, and any Q(B)/ChartAsk or Collatz conclusion
are NOT established here. -/

namespace SharpFourPhaseOrders

def aff (P f v : ℝ) : ℝ := P * v + (1 - P) * f

/-- ACDE value from block multipliers X, Y, U, V and parameter c. -/
def acde (X Y U V c : ℝ) : ℝ :=
  aff V 2 (aff U (-c) (aff Y c (aff X (-2) 0)))

theorem acde_formula (X Y U V c : ℝ) :
    acde X Y U V c =
      2 * (X * Y * U * V) - (2 + c) * (Y * U * V) + 2 * c * (U * V)
        - (c + 2) * V + 2 := by
  simp only [acde, aff]
  ring

theorem cdea_formula (X Y U V c : ℝ) :
    aff X (-2) (aff V 2 (aff U (-c) (aff Y c 0))) =
      -c * (X * Y * U * V) + 2 * c * (X * U * V) - (c + 2) * (X * V)
        + 4 * X - 2 := by
  simp only [aff]
  ring

/-- CDEA factorisation: ACDE - CDEA = (1 - X) * B1. -/
theorem acde_sub_cdea (X Y U V c : ℝ) :
    acde X Y U V c -
        aff X (-2) (aff V 2 (aff U (-c) (aff Y c 0))) =
      (1 - X) * (U * V * (2 * c - (c + 2) * Y) - (c + 2) * V + 4) := by
  rw [acde_formula, cdea_formula]
  ring

/-- DEAC: D then E then A then C. -/
theorem deac_formula (X Y U V c : ℝ) :
    aff Y c (aff X (-2) (aff V 2 (aff U (-c) 0))) =
      c * (X * Y * U * V) - (c + 2) * (X * Y * V) + 4 * (X * Y)
        - (c + 2) * Y + c := by
  simp only [aff]
  ring

/-- EACD: E then A then C then D. -/
theorem eacd_formula (X Y U V c : ℝ) :
    aff U (-c) (aff Y c (aff X (-2) (aff V 2 0))) =
      -2 * (X * Y * U * V) + 4 * (U * X * Y) - (c + 2) * (U * Y)
        + 2 * c * U - c := by
  simp only [aff]
  ring

/-- ECDA: E then C then D then A. -/
theorem ecda_formula (X Y U V c : ℝ) :
    aff X (-2) (aff U (-c) (aff Y c (aff V 2 0))) =
      -2 * (X * Y * U * V) + (2 - c) * (U * X * Y) + 2 * c * (U * X)
        + (2 - c) * X - 2 := by
  simp only [aff]
  ring

theorem acde_shift1_formula (X Y U V c : ℝ) :
    acde (X / 2) (2 * Y) (3 * U / 2) (2 * V / 3) c =
      2 * (X * Y * U * V) - 2 * (2 + c) * (Y * U * V) + 2 * c * (U * V)
        - (2 / 3) * (c + 2) * V + 2 := by
  rw [acde_formula]
  ring

theorem acde_shift2_formula (X Y U V c : ℝ) :
    acde (X / 4) (4 * Y) (9 * U / 4) (4 * V / 9) c =
      2 * (X * Y * U * V) - 4 * (2 + c) * (Y * U * V) + 2 * c * (U * V)
        - (4 / 9) * (c + 2) * V + 2 := by
  rw [acde_formula]
  ring

/-- CDEA slope identity: ACDE(s-2) - CDEA = Diff2(0) - B1 * X. -/
theorem acde_shift2_sub_cdea (X Y U V c : ℝ) :
    acde (X / 4) (4 * Y) (9 * U / 4) (4 * V / 9) c -
        aff X (-2) (aff V 2 (aff U (-c) (aff Y c 0))) =
      (U * V * (2 * c - 4 * (c + 2) * Y) - (4 / 9) * (c + 2) * V + 4)
        - (U * V * (2 * c - (c + 2) * Y) - (c + 2) * V + 4) * X := by
  rw [acde_shift2_formula, cdea_formula]
  ring

end SharpFourPhaseOrders
