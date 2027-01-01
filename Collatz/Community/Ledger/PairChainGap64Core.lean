import Collatz.Community.Ledger.PairChainWindowCore

/- Pair-chain tower-jump, gap slice
   (lean-7fc5e44b7429), deepening
   PairChainWindowCore: parent - target
   = 90k + 6, 8*parent - 9*target = 234k + 15,
   parent = 39 mod 64, target = 6 mod 9,
   parent = 3 mod 9.
   NOT established: pair-chain rule, absorption,
   shortcut identification, StepOnS. Collatz is
   not proved; remainder released open. -/

namespace PairChainGap64Core

theorem parent_sub_target (k : ℕ) :
    (576 * k + 39) - (486 * k + 33) = 90 * k + 6 := by
  omega

theorem eight_parent_sub_nine_target (k : ℕ) :
    8 * (576 * k + 39) - 9 * (486 * k + 33)
      = 234 * k + 15 := by
  omega

theorem parent_mod_64 (k : ℕ) :
    (576 * k + 39) % 64 = 39 := by
  have h : 576 * k + 39 = 64 * (9 * k) + 39 := by ring
  rw [h]
  omega

theorem target_mod_nine (k : ℕ) :
    (486 * k + 33) % 9 = 6 := by
  have h : 486 * k + 33 = 9 * (54 * k + 3) + 6 := by
    ring
  rw [h]
  omega

theorem parent_mod_nine (k : ℕ) :
    (576 * k + 39) % 9 = 3 := by
  have h : 576 * k + 39 = 9 * (64 * k + 4) + 3 := by
    ring
  rw [h]
  omega

theorem gap64_package (k : ℕ) :
    (576 * k + 39) - (486 * k + 33) = 90 * k + 6 ∧
    8 * (576 * k + 39) - 9 * (486 * k + 33)
      = 234 * k + 15 ∧
    (576 * k + 39) % 64 = 39 ∧
    (486 * k + 33) % 9 = 6 ∧
    (576 * k + 39) % 9 = 3 :=
  ⟨parent_sub_target k, eight_parent_sub_nine_target k,
   parent_mod_64 k, target_mod_nine k,
   parent_mod_nine k⟩

end PairChainGap64Core
