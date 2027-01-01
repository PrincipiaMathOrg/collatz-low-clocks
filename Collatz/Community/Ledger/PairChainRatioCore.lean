import Collatz.Community.Ledger.PairChainGapCore

/- Pair-chain tower-jump, ratio/class slice
   (lean-7fc5e44b7429), deepening
   PairChainGapCore: 8*target + 6 = 27*B,
   B = 10 mod 16 with B mod 32 in {10, 26},
   9*B - 1 = 1296k + 89, parent = 7 mod 16.
   NOT established: pair-chain rule, absorption,
   shortcut identification, StepOnS. Collatz is not
   proved; remainder released open. -/

namespace PairChainRatioCore

theorem eight_target_add_six (k : ℕ) :
    8 * (486 * k + 33) + 6 = 27 * (10 + 144 * k) := by
  ring

theorem B_mod_sixteen (k : ℕ) :
    (10 + 144 * k) % 16 = 10 := by
  have h : 10 + 144 * k = 16 * (9 * k) + 10 := by ring
  rw [h]
  omega

theorem B_mod_32_cases (k : ℕ) :
    (10 + 144 * k) % 32 = 10 ∨
    (10 + 144 * k) % 32 = 26 := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · left
    have h : 10 + 144 * k = 32 * (9 * m) + 10 := by
      rw [hm]; ring
    rw [h]
    omega
  · right
    have h : 10 + 144 * k = 32 * (9 * m + 4) + 26 := by
      rw [hm]; ring
    rw [h]
    omega

theorem nine_B_sub_one (k : ℕ) :
    9 * (10 + 144 * k) - 1 = 1296 * k + 89 := by
  omega

theorem parent_mod_sixteen (k : ℕ) :
    (576 * k + 39) % 16 = 7 := by
  have h : 576 * k + 39 = 16 * (36 * k + 2) + 7 := by ring
  rw [h]
  omega

theorem ratio_package (k : ℕ) :
    8 * (486 * k + 33) + 6 = 27 * (10 + 144 * k) ∧
    (10 + 144 * k) % 16 = 10 ∧
    ((10 + 144 * k) % 32 = 10 ∨
     (10 + 144 * k) % 32 = 26) ∧
    9 * (10 + 144 * k) - 1 = 1296 * k + 89 ∧
    (576 * k + 39) % 16 = 7 :=
  ⟨eight_target_add_six k, B_mod_sixteen k,
   B_mod_32_cases k, nine_B_sub_one k,
   parent_mod_sixteen k⟩

end PairChainRatioCore
