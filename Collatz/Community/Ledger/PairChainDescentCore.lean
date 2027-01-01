import Collatz.Community.Ledger.PairChainRatioCore

/- Pair-chain tower-jump, descent slice
   (lean-7fc5e44b7429), deepening
   PairChainRatioCore: exact descent ratio
   32*target = 27*parent + 3, parent + target
   = 18*(59k+4), parent = 3 mod 18, target
   = 15 mod 18, B = 1 mod 9, and both
   parent/3 and target/3 odd.
   NOT established: pair-chain rule, absorption,
   shortcut identification, StepOnS. Collatz is
   not proved; remainder released open. -/

namespace PairChainDescentCore

theorem descent_ratio (k : ℕ) :
    32 * (486 * k + 33) = 27 * (576 * k + 39) + 3 := by
  ring

theorem parent_add_target (k : ℕ) :
    (576 * k + 39) + (486 * k + 33)
      = 18 * (59 * k + 4) := by
  ring

theorem parent_mod_eighteen (k : ℕ) :
    (576 * k + 39) % 18 = 3 := by
  have h : 576 * k + 39 = 18 * (32 * k + 2) + 3 := by
    ring
  rw [h]
  omega

theorem target_mod_eighteen (k : ℕ) :
    (486 * k + 33) % 18 = 15 := by
  have h : 486 * k + 33 = 18 * (27 * k + 1) + 15 := by
    ring
  rw [h]
  omega

theorem B_mod_nine (k : ℕ) :
    (10 + 144 * k) % 9 = 1 := by
  have h : 10 + 144 * k = 9 * (16 * k + 1) + 1 := by
    ring
  rw [h]
  omega

theorem target_quotient_odd (k : ℕ) :
    (486 * k + 33) = 3 * (162 * k + 11) ∧
    (162 * k + 11) % 2 = 1 := by
  constructor
  · ring
  · have h : 162 * k + 11 = 2 * (81 * k + 5) + 1 := by
      ring
    rw [h]
    omega

theorem parent_quotient_odd (k : ℕ) :
    (576 * k + 39) = 3 * (192 * k + 13) ∧
    (192 * k + 13) % 2 = 1 := by
  constructor
  · ring
  · have h : 192 * k + 13 = 2 * (96 * k + 6) + 1 := by
      ring
    rw [h]
    omega

theorem descent_package (k : ℕ) :
    32 * (486 * k + 33) = 27 * (576 * k + 39) + 3 ∧
    (576 * k + 39) + (486 * k + 33)
      = 18 * (59 * k + 4) ∧
    (576 * k + 39) % 18 = 3 ∧
    (486 * k + 33) % 18 = 15 ∧
    (10 + 144 * k) % 9 = 1 :=
  ⟨descent_ratio k, parent_add_target k,
   parent_mod_eighteen k, target_mod_eighteen k,
   B_mod_nine k⟩

end PairChainDescentCore
