import Collatz.Community.Ledger.PairChainElevenThirteenCore

/- Pair-chain tower-jump, 49-57 slice
   (lean-7fc5e44b7429): 49*parent - 57*target
   = 522 * k + 30, parent = 576k+39,
   target = 486k+33.
   NOT established: pair-chain rule,
   absorption, shortcut identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace PairChain4957Core

theorem combo_49_57 (k : ℕ) :
    49 * (576 * k + 39) - 57 * (486 * k + 33)
      = 522 * k + 30 := by
  omega

theorem combo_49_57_package (k : ℕ) :
    49 * (576 * k + 39) - 57 * (486 * k + 33)
      = 522 * k + 30 ∧
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k :=
  ⟨combo_49_57 k,
   PairChainElevenThirteenCore.eleven_parent_sub_thirteen_target k⟩

end PairChain4957Core
