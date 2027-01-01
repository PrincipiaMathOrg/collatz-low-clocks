import Collatz.Community.Ledger.MersenneCrossed52Mod3Core

/- Staged slice (lean-e357e8803121): covered minus missing exact.
   NOT established: certificates, Q, B, cofactor.
   Collatz is not proved. -/

namespace MersenneCrossed52DiffCore
theorem diffs : 135747237660 - 125172025572 = 10575212088 ∧
    2 * 135747237660 - 260919263232 = 10575212088 ∧
    260919263232 - 2 * 125172025572 = 10575212088 := by norm_num
theorem diff_package : 135747237660 - 125172025572 = 10575212088 := diffs.1
end MersenneCrossed52DiffCore
