import Mathlib.Tactic

namespace Deficit32

theorem deficit_bound (d : ℕ) (h : d < 32) : d ≤ 31 := by omega
theorem crt_period (x p : ℕ) : (x + p) % p = x % p := Nat.add_mod_right x p

end Deficit32
