import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 44-51 slice
   (lean-7fc5e44b7429): 44*parent - 51*target
   = 558 * k + 33, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain4451Core

theorem combo_44_51 (k : ℕ) :
    44 * (576 * k + 39) - 51 * (486 * k + 33)
      = 558 * k + 33 := by
  omega

theorem combo_44_51_package (k : ℕ) :
    44 * (576 * k + 39) - 51 * (486 * k + 33)
      = 558 * k + 33 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_44_51 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain4451Core
