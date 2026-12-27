import Collatz.Community.Ledger.PairChainDescentCore

/- Pair-chain tower-jump, window slice
   (lean-7fc5e44b7429), deepening
   PairChainDescentCore: descent window
   5*parent < 6*target and 7*target < 6*parent
   (so target/parent lies strictly between 5/6
   and 6/7), parent = 7 mod 32, B = 10 mod 48,
   parent = 39 mod 48.
   NOT established: pair-chain rule, absorption,
   shortcut identification, StepOnS. Collatz is
   not proved; remainder released open. -/

namespace PairChainWindowCore

theorem target_lt_parent (k : ℕ) :
    486 * k + 33 < 576 * k + 39 := by omega

theorem five_parent_lt_six_target (k : ℕ) :
    5 * (576 * k + 39) < 6 * (486 * k + 33) := by
  omega

theorem seven_target_lt_six_parent (k : ℕ) :
    7 * (486 * k + 33) < 6 * (576 * k + 39) := by
  omega

theorem parent_mod_32 (k : ℕ) :
    (576 * k + 39) % 32 = 7 := by
  have h : 576 * k + 39 = 32 * (18 * k + 1) + 7 := by
    ring
  rw [h]
  omega

theorem B_mod_48 (k : ℕ) :
    (10 + 144 * k) % 48 = 10 := by
  have h : 10 + 144 * k = 48 * (3 * k) + 10 := by ring
  rw [h]
  omega

theorem parent_mod_48 (k : ℕ) :
    (576 * k + 39) % 48 = 39 := by
  have h : 576 * k + 39 = 48 * (12 * k) + 39 := by ring
  rw [h]
  omega

theorem window_package (k : ℕ) :
    486 * k + 33 < 576 * k + 39 ∧
    5 * (576 * k + 39) < 6 * (486 * k + 33) ∧
    7 * (486 * k + 33) < 6 * (576 * k + 39) ∧
    (576 * k + 39) % 32 = 7 ∧
    (10 + 144 * k) % 48 = 10 ∧
    (576 * k + 39) % 48 = 39 :=
  ⟨target_lt_parent k, five_parent_lt_six_target k,
   seven_target_lt_six_parent k, parent_mod_32 k,
   B_mod_48 k, parent_mod_48 k⟩

end PairChainWindowCore
