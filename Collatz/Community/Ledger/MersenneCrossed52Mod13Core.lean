import Collatz.Community.Ledger.MersenneCrossed52Mod11Core

/- Staged slice (lean-e357e8803121): table residues mod 13.
   NOT established: certificates, Q, B, cofactor.
   Collatz is not proved. -/

namespace MersenneCrossed52Mod13Core
theorem mods : 260919263232 % 13 = 4 ∧ 135747237660 % 13 = 8 ∧
    125172025572 % 13 = 9 := by norm_num
theorem mod13_package : 135747237660 % 13 = 8 := mods.2.1
end MersenneCrossed52Mod13Core
