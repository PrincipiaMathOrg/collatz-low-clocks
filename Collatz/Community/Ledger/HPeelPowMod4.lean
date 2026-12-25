import Mathlib
import Collatz.Community.Ledger.HPeelBPos
import Collatz.Community.Ledger.HPeelMod4

/- Pow-three mod-4 companion (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPowMod4

theorem pow_three_two_mul_mod_four (m : ℕ) : (3 ^ (2 * m)) % 4 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have h : 3 ^ (2 * (m + 1)) = 9 * 3 ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 from by omega, pow_add]
        ring
      rw [h]
      omega

theorem pow_three_two_mul_add_one_mod_four (m : ℕ) :
    (3 ^ (2 * m + 1)) % 4 = 3 := by
  have h : 3 ^ (2 * m + 1) = 3 * 3 ^ (2 * m) := by
    rw [pow_add]
    ring
  rw [h]
  have ih := pow_three_two_mul_mod_four m
  omega

end Collatz.Community.Ledger.HPeelPowMod4
