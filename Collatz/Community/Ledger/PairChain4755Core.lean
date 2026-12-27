import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 47-55 slice
   (lean-7fc5e44b7429): 47*parent - 55*target
   = 342 * k + 18, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain4755Core

theorem combo_47_55 (k : ℕ) :
    47 * (576 * k + 39) - 55 * (486 * k + 33)
      = 342 * k + 18 := by
  omega

theorem combo_47_55_package (k : ℕ) :
    47 * (576 * k + 39) - 55 * (486 * k + 33)
      = 342 * k + 18 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_47_55 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain4755Core
