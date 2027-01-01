import Collatz.Community.Ledger.PairChainClass128Core

/- Pair-chain tower-jump, mod-81 slice
   (lean-7fc5e44b7429), deepening
   PairChainClass128Core: target = 33 mod 81
   and 16*target - 9*parent = 2592k + 177.
   NOT established: pair-chain rule, absorption,
   shortcut identification, StepOnS. Collatz is
   not proved; remainder released open. -/

namespace PairChainMod81Core

theorem target_mod_81 (k : ℕ) :
    (486 * k + 33) % 81 = 33 := by
  have h : 486 * k + 33 = 81 * (6 * k) + 33 := by
    ring
  rw [h]
  omega

theorem sixteen_target_sub_nine_parent (k : ℕ) :
    16 * (486 * k + 33) - 9 * (576 * k + 39)
      = 2592 * k + 177 := by
  omega

theorem mod81_package (k : ℕ) :
    (486 * k + 33) % 81 = 33 ∧
    16 * (486 * k + 33) - 9 * (576 * k + 39)
      = 2592 * k + 177 :=
  ⟨target_mod_81 k, sixteen_target_sub_nine_parent k⟩

end PairChainMod81Core
