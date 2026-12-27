import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 17-20 slice
   (lean-7fc5e44b7429): 17*parent - 20*target
   = 72 * k + 3, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain1720Core

theorem combo_17_20 (k : ℕ) :
    17 * (576 * k + 39) - 20 * (486 * k + 33)
      = 72 * k + 3 := by
  omega

theorem combo_17_20_package (k : ℕ) :
    17 * (576 * k + 39) - 20 * (486 * k + 33)
      = 72 * k + 3 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_17_20 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain1720Core
