import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 43-50 slice
   (lean-7fc5e44b7429): 43*parent - 50*target
   = 468 * k + 27, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain4350Core

theorem combo_43_50 (k : ℕ) :
    43 * (576 * k + 39) - 50 * (486 * k + 33)
      = 468 * k + 27 := by
  omega

theorem combo_43_50_package (k : ℕ) :
    43 * (576 * k + 39) - 50 * (486 * k + 33)
      = 468 * k + 27 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_43_50 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain4350Core
