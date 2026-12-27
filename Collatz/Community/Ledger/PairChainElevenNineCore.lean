import Collatz.Community.Ledger.PairChainFiveFourCore

/- Pair-chain tower-jump, eleven-nine slice
   (lean-7fc5e44b7429), deepening
   PairChainFiveFourCore: 11*target - 9*parent
   = 162k + 12.
   NOT established: pair-chain rule, absorption,
   shortcut identification, StepOnS. Collatz is
   not proved; remainder released open. -/

namespace PairChainElevenNineCore

theorem eleven_target_sub_nine_parent (k : ℕ) :
    11 * (486 * k + 33) - 9 * (576 * k + 39)
      = 162 * k + 12 := by
  omega

theorem eleven_nine_package (k : ℕ) :
    11 * (486 * k + 33) - 9 * (576 * k + 39)
      = 162 * k + 12 ∧
    5 * (486 * k + 33) - 4 * (576 * k + 39)
      = 126 * k + 9 :=
  ⟨eleven_target_sub_nine_parent k,
   PairChainFiveFourCore.five_target_sub_four_parent k⟩

end PairChainElevenNineCore
