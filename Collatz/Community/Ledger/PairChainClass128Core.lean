import Collatz.Community.Ledger.PairChainGap64Core

/- Pair-chain tower-jump, class slice
   (lean-7fc5e44b7429), deepening
   PairChainGap64Core: 4*target - 3*parent
   = 216k + 15, target = 6 mod 27, parent
   mod 128 is 39 or 103.
   NOT established: pair-chain rule, absorption,
   shortcut identification, StepOnS. Collatz is
   not proved; remainder released open. -/

namespace PairChainClass128Core

theorem four_target_sub_three_parent (k : ℕ) :
    4 * (486 * k + 33) - 3 * (576 * k + 39)
      = 216 * k + 15 := by
  omega

theorem target_mod_27 (k : ℕ) :
    (486 * k + 33) % 27 = 6 := by
  have h : 486 * k + 33 = 27 * (18 * k + 1) + 6 := by
    ring
  rw [h]
  omega

theorem parent_mod_128 (k : ℕ) :
    (576 * k + 39) % 128 = 39 ∨
    (576 * k + 39) % 128 = 103 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    have h : 576 * (m + m) + 39
        = 128 * (9 * m) + 39 := by ring
    rw [h]
    omega
  · right
    have h : 576 * (2 * m + 1) + 39
        = 128 * (9 * m + 4) + 103 := by ring
    rw [h]
    omega

theorem class128_package (k : ℕ) :
    4 * (486 * k + 33) - 3 * (576 * k + 39)
      = 216 * k + 15 ∧
    (486 * k + 33) % 27 = 6 ∧
    ((576 * k + 39) % 128 = 39 ∨
     (576 * k + 39) % 128 = 103) :=
  ⟨four_target_sub_three_parent k, target_mod_27 k,
   parent_mod_128 k⟩

end PairChainClass128Core
