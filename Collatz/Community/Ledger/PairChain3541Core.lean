import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 35-41 slice
   (lean-7fc5e44b7429): 35*parent - 41*target
   = 234 * k + 12, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain3541Core

theorem combo_35_41 (k : ℕ) :
    35 * (576 * k + 39) - 41 * (486 * k + 33)
      = 234 * k + 12 := by
  omega

theorem combo_35_41_package (k : ℕ) :
    35 * (576 * k + 39) - 41 * (486 * k + 33)
      = 234 * k + 12 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_35_41 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain3541Core
