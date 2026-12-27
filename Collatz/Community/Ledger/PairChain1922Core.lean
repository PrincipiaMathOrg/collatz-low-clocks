import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 19-22 slice
   (lean-7fc5e44b7429): 19*parent - 22*target
   = 252 * k + 15, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain1922Core

theorem combo_19_22 (k : ℕ) :
    19 * (576 * k + 39) - 22 * (486 * k + 33)
      = 252 * k + 15 := by
  omega

theorem combo_19_22_package (k : ℕ) :
    19 * (576 * k + 39) - 22 * (486 * k + 33)
      = 252 * k + 15 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_19_22 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain1922Core
