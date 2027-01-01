import Collatz.Community.Ledger.MersenneCrossed52PctCore

/- Staged slice (lean-e357e8803121): table residues mod 7.
   NOT established: certificates, Q, B, cofactor.
   Collatz is not proved. -/

namespace MersenneCrossed52Mod7Core
theorem mods : 260919263232 % 7 = 5 ∧ 135747237660 % 7 = 6 ∧ 125172025572 % 7 = 6 := by norm_num
theorem mod_package : 260919263232 % 7 = 5 := mods.1
end MersenneCrossed52Mod7Core
