import Collatz.Community.Ledger.PairChainMod81Core

/- Pair-chain tower-jump, seven-eight slice
   (lean-7fc5e44b7429), deepening
   PairChainMod81Core: 7*parent - 8*target
   = 144k + 9 = B - 1 where B = 144k + 10.
   NOT established: pair-chain rule, absorption,
   shortcut identification, StepOnS. Collatz is
   not proved; remainder released open. -/

namespace PairChainSevenEightCore

theorem seven_parent_sub_eight_target (k : ℕ) :
    7 * (576 * k + 39) - 8 * (486 * k + 33)
      = 144 * k + 9 := by
  omega

theorem seven_eight_eq_B_sub_one (k : ℕ) :
    7 * (576 * k + 39) - 8 * (486 * k + 33) + 1
      = 144 * k + 10 := by
  omega

theorem seven_eight_package (k : ℕ) :
    7 * (576 * k + 39) - 8 * (486 * k + 33)
      = 144 * k + 9 ∧
    7 * (576 * k + 39) - 8 * (486 * k + 33) + 1
      = 144 * k + 10 :=
  ⟨seven_parent_sub_eight_target k,
   seven_eight_eq_B_sub_one k⟩

end PairChainSevenEightCore
