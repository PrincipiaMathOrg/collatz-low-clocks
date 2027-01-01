import Collatz.Community.Ledger.MersenneCrossed52Div12Core

/- Staged slice (lean-e357e8803121): table residues mod 11.
   NOT established: certificates, Q, B, cofactor.
   Collatz is not proved. -/

namespace MersenneCrossed52Mod11Core
theorem mods : 260919263232 % 11 = 1 ∧ 135747237660 % 11 = 1 ∧
    125172025572 % 11 = 0 := by norm_num
theorem mod11_package : 135747237660 % 11 = 1 := mods.2.1
end MersenneCrossed52Mod11Core
