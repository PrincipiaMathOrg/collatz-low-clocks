import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 46-54 slice
   (lean-7fc5e44b7429): 46*parent - 54*target
   = 252 * k + 12, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain4654Core

theorem combo_46_54 (k : ℕ) :
    46 * (576 * k + 39) - 54 * (486 * k + 33)
      = 252 * k + 12 := by
  omega

theorem combo_46_54_package (k : ℕ) :
    46 * (576 * k + 39) - 54 * (486 * k + 33)
      = 252 * k + 12 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_46_54 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain4654Core
