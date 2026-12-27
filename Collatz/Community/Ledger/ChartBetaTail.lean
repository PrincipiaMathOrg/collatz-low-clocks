import Mathlib.Tactic

namespace ChartBetaTail

theorem crt_period (x p : ℕ) : (x + p) % p = x % p := Nat.add_mod_right x p
theorem tail_bound (n : ℕ) : n % 2 < 2 := Nat.mod_lt _ (by norm_num)

end ChartBetaTail
