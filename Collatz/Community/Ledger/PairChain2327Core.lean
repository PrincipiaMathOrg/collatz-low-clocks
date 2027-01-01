import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 23-27 slice
   (lean-7fc5e44b7429): 23*parent - 27*target
   = 126 * k + 6, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain2327Core

theorem combo_23_27 (k : ℕ) :
    23 * (576 * k + 39) - 27 * (486 * k + 33)
      = 126 * k + 6 := by
  omega

theorem combo_23_27_package (k : ℕ) :
    23 * (576 * k + 39) - 27 * (486 * k + 33)
      = 126 * k + 6 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_23_27 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain2327Core
