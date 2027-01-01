import Mathlib
import Collatz.Community.Ledger.HPeelBMod8
import Collatz.Community.Ledger.HPeelMod16

/- Pow-three mod-16 companion (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPowMod16

theorem pow_three_four_mul_mod_sixteen (m : ℕ) : (3 ^ (4 * m)) % 16 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have h : 3 ^ (4 * (m + 1)) = 81 * 3 ^ (4 * m) := by
        rw [show 4 * (m + 1) = 4 * m + 4 from by omega, pow_add]
        ring
      rw [h]
      omega

theorem pow_three_four_mul_add_one_mod_sixteen (m : ℕ) :
    (3 ^ (4 * m + 1)) % 16 = 3 := by
  have h : 3 ^ (4 * m + 1) = 3 * 3 ^ (4 * m) := by
    rw [pow_add]
    ring
  rw [h]
  have ih := pow_three_four_mul_mod_sixteen m
  omega

theorem pow_three_four_mul_add_two_mod_sixteen (m : ℕ) :
    (3 ^ (4 * m + 2)) % 16 = 9 := by
  have h : 3 ^ (4 * m + 2) = 9 * 3 ^ (4 * m) := by
    rw [pow_add]
    ring
  rw [h]
  have ih := pow_three_four_mul_mod_sixteen m
  omega

theorem pow_three_four_mul_add_three_mod_sixteen (m : ℕ) :
    (3 ^ (4 * m + 3)) % 16 = 11 := by
  have h : 3 ^ (4 * m + 3) = 27 * 3 ^ (4 * m) := by
    rw [pow_add]
    ring
  rw [h]
  have ih := pow_three_four_mul_mod_sixteen m
  omega

end Collatz.Community.Ledger.HPeelPowMod16
