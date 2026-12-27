import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 25-29 slice
   (lean-7fc5e44b7429): 25*parent - 29*target
   = 306 * k + 18, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain2529Core

theorem combo_25_29 (k : ℕ) :
    25 * (576 * k + 39) - 29 * (486 * k + 33)
      = 306 * k + 18 := by
  omega

theorem combo_25_29_package (k : ℕ) :
    25 * (576 * k + 39) - 29 * (486 * k + 33)
      = 306 * k + 18 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_25_29 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain2529Core
