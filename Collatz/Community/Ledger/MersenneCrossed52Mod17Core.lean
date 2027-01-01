import Collatz.Community.Ledger.MersenneCrossed52Div4Core

/- Staged slice (lean-e357e8803121): table residues mod 17.
   NOT established: certificates, Q, B, cofactor.
   Collatz is not proved. -/

namespace MersenneCrossed52Mod17Core
theorem mods : 260919263232 % 17 = 14 ∧ 135747237660 % 17 = 1 ∧
    125172025572 % 17 = 13 := by norm_num
theorem mod17_package : 135747237660 % 17 = 1 := mods.2.1
end MersenneCrossed52Mod17Core
