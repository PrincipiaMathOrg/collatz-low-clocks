import Collatz.Community.Ledger.PairChainFormsCore

/- Pair-chain tower-jump, B-class slice
   (lean-7fc5e44b7429), deepening
   PairChainFormsCore: B = 10 + 144k is even,
   1 mod 9, 10 mod 144, and B < target < parent.
   NOT established: pair-chain rule, absorption,
   shortcut identification, StepOnS. Collatz is not
   proved; remainder released open. -/

namespace PairChainBClassCore

theorem B_even (k : ℕ) : Even (10 + 144 * k) :=
  ⟨5 + 72 * k, by ring⟩

theorem B_mod_nine (k : ℕ) : (10 + 144 * k) % 9 = 1 := by
  have h : 10 + 144 * k = 9 * (16 * k + 1) + 1 := by ring
  rw [h]
  omega

theorem B_mod_144 (k : ℕ) : (10 + 144 * k) % 144 = 10 := by
  have h : 10 + 144 * k = 144 * k + 10 := by ring
  rw [h]
  omega

theorem B_lt_target (k : ℕ) :
    10 + 144 * k < 486 * k + 33 := by omega

theorem target_lt_parent (k : ℕ) :
    486 * k + 33 < 576 * k + 39 := by omega

theorem chain_B_target_parent (k : ℕ) :
    10 + 144 * k < 486 * k + 33 ∧
    486 * k + 33 < 576 * k + 39 :=
  ⟨B_lt_target k, target_lt_parent k⟩

theorem parent_eq_four_B_sub_one (k : ℕ) :
    576 * k + 39 = 4 * (10 + 144 * k) - 1 := by omega

theorem B_positive (k : ℕ) : 0 < 10 + 144 * k := by omega

theorem B_class_package (k : ℕ) :
    Even (10 + 144 * k) ∧ (10 + 144 * k) % 9 = 1 ∧
    (10 + 144 * k) % 144 = 10 ∧
    10 + 144 * k < 486 * k + 33 ∧
    486 * k + 33 < 576 * k + 39 :=
  ⟨B_even k, B_mod_nine k, B_mod_144 k,
   B_lt_target k, target_lt_parent k⟩

end PairChainBClassCore
