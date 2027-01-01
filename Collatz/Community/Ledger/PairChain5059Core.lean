import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 50-59 slice
   (lean-7fc5e44b7429): 50*parent - 59*target
   = 126 * k + 3, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain5059Core

theorem combo_50_59 (k : ℕ) :
    50 * (576 * k + 39) - 59 * (486 * k + 33)
      = 126 * k + 3 := by
  omega

theorem combo_50_59_package (k : ℕ) :
    50 * (576 * k + 39) - 59 * (486 * k + 33)
      = 126 * k + 3 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_50_59 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain5059Core
