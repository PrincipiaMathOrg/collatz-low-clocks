import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 41-48 slice
   (lean-7fc5e44b7429): 41*parent - 48*target
   = 288 * k + 15, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain4148Core

theorem combo_41_48 (k : ℕ) :
    41 * (576 * k + 39) - 48 * (486 * k + 33)
      = 288 * k + 15 := by
  omega

theorem combo_41_48_package (k : ℕ) :
    41 * (576 * k + 39) - 48 * (486 * k + 33)
      = 288 * k + 15 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_41_48 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain4148Core
