import Collatz.Community.Ledger.MersenneCrossed52DiffCore

/- Staged slice (lean-e357e8803121): covered share strictly between 52 and 53 percent.
   NOT established: certificates, Q, B, cofactor.
   Collatz is not proved. -/

namespace MersenneCrossed52PctCore
theorem pct : 52 * 260919263232 < 100 * 135747237660 ∧
    100 * 135747237660 < 53 * 260919263232 := by norm_num
theorem pct_package : 52 * 260919263232 < 100 * 135747237660 := pct.1
end MersenneCrossed52PctCore
