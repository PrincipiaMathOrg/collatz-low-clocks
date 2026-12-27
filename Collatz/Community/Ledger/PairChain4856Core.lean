import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 48-56 slice
   (lean-7fc5e44b7429): 48*parent - 56*target
   = 432 * k + 24, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain4856Core

theorem combo_48_56 (k : ℕ) :
    48 * (576 * k + 39) - 56 * (486 * k + 33)
      = 432 * k + 24 := by
  omega

theorem combo_48_56_package (k : ℕ) :
    48 * (576 * k + 39) - 56 * (486 * k + 33)
      = 432 * k + 24 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_48_56 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain4856Core
