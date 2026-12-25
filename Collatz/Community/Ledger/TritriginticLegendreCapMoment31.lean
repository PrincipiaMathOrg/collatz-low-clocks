import Mathlib
import Collatz.Community.Ledger.TritriginticLegendreCapMomentGeneric

/-!
Tritrigintic Legendre cap moment 31 (thinking-g), abstract closed form.
Split for the check limit; no census/persistence/route identification claimed.
-/

namespace TritriginticLegendreCap

open intervalIntegral

noncomputable section

theorem moment31 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 31 * (basis u / 2) = 0 := by
  rw [moment_eq_basis_moment (by norm_num : 31 ≤ 33) k, basis_moment31]

end

end TritriginticLegendreCap

#print axioms TritriginticLegendreCap.moment31
