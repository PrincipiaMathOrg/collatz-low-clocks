import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 29-34 slice
   (lean-7fc5e44b7429): 29*parent - 34*target
   = 180 * k + 9, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain2934Core

theorem combo_29_34 (k : ℕ) :
    29 * (576 * k + 39) - 34 * (486 * k + 33)
      = 180 * k + 9 := by
  omega

theorem combo_29_34_package (k : ℕ) :
    29 * (576 * k + 39) - 34 * (486 * k + 33)
      = 180 * k + 9 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_29_34 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain2934Core
