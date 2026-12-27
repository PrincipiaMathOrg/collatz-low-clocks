import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 51-60 slice
   (lean-7fc5e44b7429): 51*parent - 60*target
   = 216 * k + 9, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain5160Core

theorem combo_51_60 (k : ℕ) :
    51 * (576 * k + 39) - 60 * (486 * k + 33)
      = 216 * k + 9 := by
  omega

theorem combo_51_60_package (k : ℕ) :
    51 * (576 * k + 39) - 60 * (486 * k + 33)
      = 216 * k + 9 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_51_60 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain5160Core
