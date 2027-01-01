import Collatz.Community.Ledger.MersenneCrossed52Mod17Core

/- Staged slice (lean-e357e8803121): table residues mod 19.
   NOT established: certificates, Q, B, cofactor.
   Collatz is not proved. -/

namespace MersenneCrossed52Mod19Core
theorem mods : 260919263232 % 19 = 13 ∧ 135747237660 % 19 = 15 ∧
    125172025572 % 19 = 17 := by norm_num
theorem mod19_package : 135747237660 % 19 = 15 := mods.2.1
end MersenneCrossed52Mod19Core
