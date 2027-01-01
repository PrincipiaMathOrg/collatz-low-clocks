import Collatz.Community.Ledger.MersenneCrossed52Mod13Core

/- Staged slice (lean-e357e8803121): table entries divided by 4 exact.
   NOT established: certificates, Q, B, cofactor.
   Collatz is not proved. -/

namespace MersenneCrossed52Div4Core
theorem divs : 260919263232 / 4 = 65229815808 ∧ 135747237660 / 4 = 33936809415 ∧
    125172025572 / 4 = 31293006393 := by norm_num
theorem div4_package : 135747237660 / 4 = 33936809415 := divs.2.1
end MersenneCrossed52Div4Core
