import Collatz.Community.Ledger.GReturnArmCore

/- H2 mass moments / physical ticket catalogue
   (lean-f4b6cae3e8bb), staged core. The two-child
   inequality arithmetic of n-9c6983473b: child factors,
   invariant preservation, initial weight, node charge,
   and the exact final bound from the printed A and B.
   NOT established here: the deduplicated ticket set,
   CRT intersections, Raised exclusion, grades i,j >= 6
   for actual tickets, the 628-row grouping, or that
   the printed A and B equal the catalogue sums.
   Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.H2MassMomentCore

/-- Child factors sum to 697/720 < 1. -/
theorem child_factors :
    (17 : ℚ) / 48 + 221 / 360 = 697 / 720 ∧
      (697 : ℚ) / 720 < 1 := by
  norm_num

/-- Tree cost: T ≤ w + (697/720) * T gives T ≤ 720w/23. -/
theorem tree_cost {T w : ℚ} (h : T ≤ w + 697 / 720 * T) :
    T ≤ 720 / 23 * w := by
  linarith

/-- Initial weight: w = x/10 + 5x²y/2 satisfies
    w² - x³y = (x/10 - 5x²y/2)² ≥ 0. -/
theorem initial_weight (x y : ℚ) :
    (x / 10 + 5 * x ^ 2 * y / 2) ^ 2 - x ^ 3 * y =
      (x / 10 - 5 * x ^ 2 * y / 2) ^ 2 ∧
      x ^ 3 * y ≤ (x / 10 + 5 * x ^ 2 * y / 2) ^ 2 := by
  constructor
  · ring
  · nlinarith [sq_nonneg (x / 10 - 5 * x ^ 2 * y / 2)]

/-- Node charge: x ≥ 0, xy ≥ 1, x³y ≤ w², w ≥ 0 gives
    x ≤ w, since x² ≤ x³y ≤ w². -/
theorem node_charge {x y w : ℚ} (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hxy : 1 ≤ x * y) (hinv : x ^ 3 * y ≤ w ^ 2) :
    x ≤ w := by
  nlinarith [sq_nonneg (x - w), mul_nonneg hx hx]

/-- Invariant preservation, even child: x' = x/2, y' = y,
    w' = 17w/48. From x³y ≤ w², (x')³y' = x³y/8 and
    1/8 = 288/2304 ≤ 289/2304 = (17/48)². -/
theorem even_child {x y w : ℚ} (hinv : x ^ 3 * y ≤ w ^ 2) :
    (x / 2) ^ 3 * y ≤ (17 * w / 48) ^ 2 := by
  nlinarith [hinv, sq_nonneg w]

/-- Invariant preservation, odd child: x' = x/2, y' = 3y,
    w' = 221w/360. From x³y ≤ w², (x')³y' = 3x³y/8 and
    3/8 = 48600/129600 ≤ 48841/129600 = (221/360)². -/
theorem odd_child {x y w : ℚ} (hinv : x ^ 3 * y ≤ w ^ 2) :
    (x / 2) ^ 3 * (3 * y) ≤ (221 * w / 360) ^ 2 := by
  nlinarith [hinv, sq_nonneg w]

/-- Exact final bound from the printed moments
    A = 609422015922553849315587175 / D and
    B = 109788098290972601991020681633323045947939588503612440491 / D²
    with D = 6174702670603167242819821633536:
    (720/23)(A/10 + 5B/2) < 0.000535.
    That A and B are the catalogue sums is NOT proved here. -/
theorem final_bound :
    (720 : ℚ) / 23 *
        ((609422015922553849315587175 : ℚ) /
            6174702670603167242819821633536 / 10 +
          5 * ((109788098290972601991020681633323045947939588503612440491 : ℚ) /
            6174702670603167242819821633536 ^ 2) / 2) <
      535 / 1000000 := by
  norm_num

/-- Composition interface: catalogue moments plus tree
    bound giving the mass conclusion, as caller hypotheses.
    The catalogue identification is NOT proved here. -/
theorem mass_package {catalogue moments mass : Prop}
    (hc : catalogue) (hm : catalogue → moments)
    (hb : moments → mass) : mass :=
  hb (hm hc)

end CollatzConjecture.H2MassMomentCore
