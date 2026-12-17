import Collatz.Community.Ledger.CollatzSingleHeightReduction
import Collatz.Community.Ledger.Row224HeightThreeAboveFourCerts

/-! Exact integer budgets for the height-three donor step through height-four gates. -/

namespace CollatzConjecture.FootprintGrowthBudgets

open CollatzSingleHeightReduction (h4Grade)
open ThreeHeightSixGateCertificates (Form Gate)
open Row224HeightThreeAboveFourCerts (allH3Nodes H3Node)
open private H4Node H4Node.seed H4Node.gates H4Node.source allH4Nodes from
  Collatz.Community.Ledger.CollatzSingleHeightReduction

private abbrev h4Seed := H4Node.seed
private abbrev h4Gates := H4Node.gates
private abbrev h4Source := H4Node.source

set_option maxRecDepth 80000
set_option maxHeartbeats 8000000

def scale : ℕ := 10 ^ 9

def heightFourBudgets : List ℕ :=
  [18126533, 771882, 4498899, 39185673, 16432034, 4147501, 6660265, 32237901,
    3868308, 18647682, 4570419, 13122001, 41756310, 4431959, 14286610, 4504708,
    5227791, 7010775, 18057062, 55119451, 14852475, 41804380, 1532244, 11387610,
    13278326, 34260787, 13573943, 25953407, 553314, 34331367, 57321244, 24943339,
    15440023, 10312259, 685165, 16002016]

def growth (source donor : Form) : ℕ :=
  min (donor.constant / source.constant) (donor.slope / source.slope)

def heightThree (form : Form) : Bool :=
  decide (form.constant % 576 = 244 ∧ form.slope % 576 = 0)

def heightFour (form : Form) : Bool :=
  decide (form.constant % 1152 = 1108 ∧ form.slope % 1152 = 0)

def targetSeeds (form : Form) : List ℕ :=
  ((List.range 36).map fun t => (form.constant / 1152 + form.slope / 1152 * t) % 36).eraseDups

def gateBudget (source donor : Form) : ℕ :=
  let k := growth source donor
  let next := if heightThree donor then scale else
    ((targetSeeds donor).map fun r => heightFourBudgets.getD r 0).sum
  (next + k - 1) / k

private def validGate (source donor : Form) : Bool :=
  decide (0 < growth source donor) && (heightThree donor || heightFour donor)

private def validHeightFour (n : H4Node) : Bool :=
  let gates := (h4Gates n).map Gate.form
  gates.all (fun g => validGate (h4Source n) g && (heightThree g ||
    (targetSeeds g).all (fun r => decide (h4Grade r < h4Grade (h4Seed n))))) &&
    decide ((gates.map (gateBudget (h4Source n))).sum = heightFourBudgets.getD (h4Seed n) 0)

theorem height_four_budgets_checked : allH4Nodes.all validHeightFour = true := by
  decide +kernel

theorem height_three_growth_checked : allH3Nodes.all (fun n =>
    n.gates.all (fun g => validGate n.source g.form)) = true := by
  decide +kernel

def heightThreeBudget : ℕ :=
  (allH3Nodes.map fun n => (n.gates.map fun g => gateBudget n.source g.form).sum).sum

theorem height_three_budget_exact : heightThreeBudget = 158298261 := by
  decide +kernel

theorem six_mul_height_three_budget_le : 6 * heightThreeBudget ≤ scale := by
  rw [height_three_budget_exact]
  decide +kernel

#print axioms height_four_budgets_checked
#print axioms height_three_growth_checked
#print axioms height_three_budget_exact
#print axioms six_mul_height_three_budget_le

end CollatzConjecture.FootprintGrowthBudgets
