import Collatz.Community.Ledger.MersenneCrossed52Mod7Core

/- Staged slice (lean-e357e8803121): table entries divided by 12 exact.
   NOT established: certificates, Q, B, cofactor.
   Collatz is not proved. -/

namespace MersenneCrossed52Div12Core
theorem divs : 260919263232 / 12 = 21743271936 ∧ 135747237660 / 12 = 11312269805 ∧
    125172025572 / 12 = 10431002131 := by norm_num
theorem div_package : 135747237660 / 12 = 11312269805 := divs.2.1
end MersenneCrossed52Div12Core
