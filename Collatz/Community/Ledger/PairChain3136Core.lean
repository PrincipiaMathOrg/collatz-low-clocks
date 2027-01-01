import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 31-36 slice
   (lean-7fc5e44b7429): 31*parent - 36*target
   = 360 * k + 21, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain3136Core

theorem combo_31_36 (k : ℕ) :
    31 * (576 * k + 39) - 36 * (486 * k + 33)
      = 360 * k + 21 := by
  omega

theorem combo_31_36_package (k : ℕ) :
    31 * (576 * k + 39) - 36 * (486 * k + 33)
      = 360 * k + 21 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_31_36 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain3136Core
