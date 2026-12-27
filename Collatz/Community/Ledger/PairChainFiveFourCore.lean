import Collatz.Community.Ledger.PairChainSevenEightCore

/- Pair-chain tower-jump, five-four slice
   (lean-7fc5e44b7429), deepening
   PairChainSevenEightCore: 5*target - 4*parent
   = 126k + 9, target = 33 mod 243,
   parent = 7 mod 16.
   NOT established: pair-chain rule, absorption,
   shortcut identification, StepOnS. Collatz is
   not proved; remainder released open. -/

namespace PairChainFiveFourCore

theorem five_target_sub_four_parent (k : ℕ) :
    5 * (486 * k + 33) - 4 * (576 * k + 39)
      = 126 * k + 9 := by
  omega

theorem target_mod_243 (k : ℕ) :
    (486 * k + 33) % 243 = 33 := by
  have h : 486 * k + 33 = 243 * (2 * k) + 33 := by
    ring
  rw [h]
  omega

theorem parent_mod_16 (k : ℕ) :
    (576 * k + 39) % 16 = 7 := by
  have h : 576 * k + 39 = 16 * (36 * k + 2) + 7 := by
    ring
  rw [h]
  omega

theorem five_four_package (k : ℕ) :
    5 * (486 * k + 33) - 4 * (576 * k + 39)
      = 126 * k + 9 ∧
    (486 * k + 33) % 243 = 33 ∧
    (576 * k + 39) % 16 = 7 :=
  ⟨five_target_sub_four_parent k, target_mod_243 k,
   parent_mod_16 k⟩

end PairChainFiveFourCore
