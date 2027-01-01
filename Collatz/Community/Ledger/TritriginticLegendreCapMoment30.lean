import Mathlib
import Collatz.Community.Ledger.TritriginticLegendreCapMomentGeneric

/-!
Tritrigintic Legendre cap moment 30 (thinking-g), abstract closed form.
Split for the check limit; no census/persistence/route identification claimed.
-/

namespace TritriginticLegendreCap

open intervalIntegral

noncomputable section

theorem moment30 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 30 * (basis u / 2) = 0 := by
  rw [moment_eq_basis_moment (by norm_num : 30 ≤ 33) k, basis_moment30]

end

end TritriginticLegendreCap

#print axioms TritriginticLegendreCap.moment30
