import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 53-62 slice
   (lean-7fc5e44b7429): 53*parent - 62*target
   = 396 * k + 21, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain5362Core

theorem combo_53_62 (k : ℕ) :
    53 * (576 * k + 39) - 62 * (486 * k + 33)
      = 396 * k + 21 := by
  omega

theorem combo_53_62_package (k : ℕ) :
    53 * (576 * k + 39) - 62 * (486 * k + 33)
      = 396 * k + 21 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_53_62 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain5362Core
