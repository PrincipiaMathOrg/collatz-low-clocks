import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 45-53 slice
   (lean-7fc5e44b7429): 45*parent - 53*target
   = 162 * k + 6, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain4553Core

theorem combo_45_53 (k : ℕ) :
    45 * (576 * k + 39) - 53 * (486 * k + 33)
      = 162 * k + 6 := by
  omega

theorem combo_45_53_package (k : ℕ) :
    45 * (576 * k + 39) - 53 * (486 * k + 33)
      = 162 * k + 6 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_45_53 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain4553Core
