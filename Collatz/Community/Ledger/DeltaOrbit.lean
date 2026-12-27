import Mathlib.Tactic

namespace DeltaOrbit

theorem tau_even (tau : ℕ) (h : tau % 2 = 0) : ∃ k, tau = 2 * k :=
  ⟨tau / 2, by omega⟩
theorem digit_mod (d : ℕ) : d % 3 < 3 := Nat.mod_lt _ (by norm_num)

end DeltaOrbit
