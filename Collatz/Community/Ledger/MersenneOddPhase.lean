import Mathlib

/-!
# Mersenne odd-phase obstruction

Formalization of `lean-c45b4a6b7023`: if `k ≡ 436 (mod 512)` then
`17 + 243 * k` is odd.  Writing `k = 436 + 512 * t` gives
`17 + 243 * k = 105965 + 124416 * t = 2 * (52982 + 62208 * t) + 1`.
This is the odd-phase obstruction for the Mersenne `t` in the
explicit `S` parents constructed toward `StepOnS`.
-/

namespace MersenneOddPhase

/-- If `k ≡ 436 (mod 512)` then `17 + 243 * k` is odd. -/
theorem odd_of_modEq {k : ℕ} (hk : k ≡ 436 [MOD 512]) :
    Odd (17 + 243 * k) := by
  have hmod : k % 512 = 436 := hk
  have hk' : k = 436 + 512 * (k / 512) := by omega
  refine ⟨52982 + 62208 * (k / 512), ?_⟩
  omega

/-- Remainder form of the same obstruction: `k % 512 = 436`
implies `17 + 243 * k` is odd. -/
theorem odd_of_mod {k : ℕ} (hk : k % 512 = 436) :
    Odd (17 + 243 * k) := by
  apply odd_of_modEq
  exact hk

end MersenneOddPhase
