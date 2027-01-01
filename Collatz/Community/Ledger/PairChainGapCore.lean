import Collatz.Community.Ledger.PairChainBClassCore

/- Pair-chain tower-jump, gap/class slice
   (lean-7fc5e44b7429), deepening
   PairChainBClassCore: exact gaps between
   B = 10+144k, target = 486k+33, parent =
   576k+39, their parity/mod-9 classes, and
   3B < target with 2*target < 7B.
   NOT established: pair-chain rule, absorption,
   shortcut identification, StepOnS. Collatz is not
   proved; remainder released open. -/

namespace PairChainGapCore

theorem target_sub_B (k : ℕ) :
    (486 * k + 33) - (10 + 144 * k) = 342 * k + 23 := by
  omega

theorem parent_sub_target (k : ℕ) :
    (576 * k + 39) - (486 * k + 33) = 90 * k + 6 := by
  omega

theorem parent_sub_B (k : ℕ) :
    (576 * k + 39) - (10 + 144 * k) = 432 * k + 29 := by
  omega

theorem target_odd (k : ℕ) : Odd (486 * k + 33) :=
  ⟨243 * k + 16, by ring⟩

theorem parent_odd (k : ℕ) : Odd (576 * k + 39) :=
  ⟨288 * k + 19, by ring⟩

theorem target_mod_nine (k : ℕ) :
    (486 * k + 33) % 9 = 6 := by
  have h : 486 * k + 33 = 9 * (54 * k + 3) + 6 := by ring
  rw [h]
  omega

theorem parent_mod_nine (k : ℕ) :
    (576 * k + 39) % 9 = 3 := by
  have h : 576 * k + 39 = 9 * (64 * k + 4) + 3 := by ring
  rw [h]
  omega

theorem three_B_lt_target (k : ℕ) :
    3 * (10 + 144 * k) < 486 * k + 33 := by omega

theorem two_target_lt_seven_B (k : ℕ) :
    2 * (486 * k + 33) < 7 * (10 + 144 * k) := by omega

theorem gap_package (k : ℕ) :
    (486 * k + 33) - (10 + 144 * k) = 342 * k + 23 ∧
    (576 * k + 39) - (486 * k + 33) = 90 * k + 6 ∧
    Odd (486 * k + 33) ∧ Odd (576 * k + 39) ∧
    (486 * k + 33) % 9 = 6 ∧
    (576 * k + 39) % 9 = 3 ∧
    3 * (10 + 144 * k) < 486 * k + 33 ∧
    2 * (486 * k + 33) < 7 * (10 + 144 * k) :=
  ⟨target_sub_B k, parent_sub_target k, target_odd k,
   parent_odd k, target_mod_nine k, parent_mod_nine k,
   three_B_lt_target k, two_target_lt_seven_B k⟩

end PairChainGapCore
