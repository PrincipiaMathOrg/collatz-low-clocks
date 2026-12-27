import Collatz.Community.Ledger.PairChainElevenNineCore

/- Pair-chain tower-jump, eleven-thirteen slice
   (lean-7fc5e44b7429), deepening
   PairChainElevenNineCore: 11*parent
   - 13*target = 18k.
   NOT established: pair-chain rule, absorption,
   shortcut identification, StepOnS. Collatz is
   not proved; remainder released open. -/

namespace PairChainElevenThirteenCore

theorem eleven_parent_sub_thirteen_target (k : ℕ) :
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k := by
  omega

theorem eleven_thirteen_package (k : ℕ) :
    11 * (576 * k + 39) - 13 * (486 * k + 33)
      = 18 * k ∧
    11 * (486 * k + 33) - 9 * (576 * k + 39)
      = 162 * k + 12 :=
  ⟨eleven_parent_sub_thirteen_target k,
   PairChainElevenNineCore.eleven_target_sub_nine_parent k⟩

end PairChainElevenThirteenCore
