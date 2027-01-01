import Mathlib
import Collatz.Community.Ledger.TritriginticLegendreCapMomentGeneric

/-!
Tritrigintic Legendre cap moment 33 (thinking-g), abstract closed form.
Split for the check limit; no census/persistence/route identification claimed.
-/

namespace TritriginticLegendreCap

open intervalIntegral

noncomputable section

theorem moment33 (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ 33 * (basis u / 2)
      = 4611686018427387904/218253115201883182512295536369871818075 := by
  rw [moment_eq_basis_moment (by norm_num : 33 ≤ 33) k, basis_moment33]

end

end TritriginticLegendreCap

#print axioms TritriginticLegendreCap.moment33
