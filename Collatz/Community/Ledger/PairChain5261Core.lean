import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 52-61 slice
   (lean-7fc5e44b7429): 52*parent - 61*target
   = 306 * k + 15, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain5261Core

theorem combo_52_61 (k : ℕ) :
    52 * (576 * k + 39) - 61 * (486 * k + 33)
      = 306 * k + 15 := by
  omega

theorem combo_52_61_package (k : ℕ) :
    52 * (576 * k + 39) - 61 * (486 * k + 33)
      = 306 * k + 15 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_52_61 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain5261Core
