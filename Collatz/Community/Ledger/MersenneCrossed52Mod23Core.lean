import Collatz.Community.Ledger.MersenneCrossed52Mod19Core

/- Staged slice (lean-e357e8803121): table residues mod 23.
   NOT established: certificates, Q, B, cofactor.
   Collatz is not proved. -/

namespace MersenneCrossed52Mod23Core
theorem mods : 260919263232 % 23 = 16 ∧ 135747237660 % 23 = 7 ∧
    125172025572 % 23 = 9 := by norm_num
theorem mod23_package : 135747237660 % 23 = 7 := mods.2.1
end MersenneCrossed52Mod23Core
