import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 37-43 slice
   (lean-7fc5e44b7429): 37*parent - 43*target
   = 414 * k + 24, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain3743Core

theorem combo_37_43 (k : ℕ) :
    37 * (576 * k + 39) - 43 * (486 * k + 33)
      = 414 * k + 24 := by
  omega

theorem combo_37_43_package (k : ℕ) :
    37 * (576 * k + 39) - 43 * (486 * k + 33)
      = 414 * k + 24 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_37_43 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain3743Core
