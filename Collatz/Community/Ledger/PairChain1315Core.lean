import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 13-15 slice
   (lean-7fc5e44b7429): 13*parent - 15*target
   = 198 * k + 12, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain1315Core

theorem combo_13_15 (k : ℕ) :
    13 * (576 * k + 39) - 15 * (486 * k + 33)
      = 198 * k + 12 := by
  omega

theorem combo_13_15_package (k : ℕ) :
    13 * (576 * k + 39) - 15 * (486 * k + 33)
      = 198 * k + 12 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_13_15 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain1315Core
