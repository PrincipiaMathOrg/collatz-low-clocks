import Collatz.Community.Ledger.MersenneCrossed52GcdCore

/- Staged slice (lean-e357e8803121): table entries divisible by 3 and 4.
   NOT established: certificates, Q, B, cofactor.
   Collatz is not proved. -/

namespace MersenneCrossed52Mod3Core
theorem mods : 260919263232 % 3 = 0 ∧ 135747237660 % 3 = 0 ∧ 125172025572 % 3 = 0 ∧
    260919263232 % 4 = 0 ∧ 135747237660 % 4 = 0 ∧ 125172025572 % 4 = 0 := by norm_num
theorem mod_package : 135747237660 % 3 = 0 := mods.2.1
end MersenneCrossed52Mod3Core
