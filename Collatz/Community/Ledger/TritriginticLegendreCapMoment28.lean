import Mathlib
import Collatz.Community.Ledger.TritriginticLegendreCapMomentGeneric

/-!
Tritrigintic Legendre cap moment 28 (thinking-g), abstract closed form.
Split for the check limit; no census/persistence/route identification claimed.
-/

namespace TritriginticLegendreCap

open intervalIntegral

noncomputable section

theorem moment28 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 28 * (basis u / 2) = 0 := by
  rw [moment_eq_basis_moment (by norm_num : 28 ≤ 33) k, basis_moment28]

end

end TritriginticLegendreCap

#print axioms TritriginticLegendreCap.moment28
