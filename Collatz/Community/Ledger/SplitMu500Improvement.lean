import Mathlib
import Collatz.Community.Ledger.SplitMu500
import Collatz.Community.Ledger.SplitMu495

/-! SplitMu500 strict improvement over SplitMu495
(companion to SplitMu500 landed a4bcb16e and SplitMu495
landed 32263546; delegate lean-b67a7156c73f).
Exact rung comparison: mu gap 1/200, ratio gap 1/5000,
Gamma-form gap 3170000/4239852279, route gap
1585000/27262682279. Abstract-conditional ONLY: finite
checks n-d293496278 / n-a17a132420 and the log/Gamma
bridge remain outside Lean; Gamma is NOT established
in Lean. No S cover/StepOnS/Q(B)/persistence.
Consumer StepOnS/Q(B) rung comparison.
Draft lean-a 2026-12-18. -/

namespace SplitMu500Improvement

/-- Strict rung gains of mu = 1/2 over mu = 99/200, exact. -/
theorem improvement_arith :
    (1 / 2 : ℚ) - 99 / 200 = 1 / 200
      ∧ (1101 / 5000 : ℚ) - 11 / 50 = 1 / 5000
      ∧ (11 / 50 : ℚ) < 1101 / 5000
      ∧ (10000 / 6513 : ℚ) < 1000000 / 650983
      ∧ (1000000 / 650983 : ℚ) - 10000 / 6513
          = 3170000 / 4239852279
      ∧ (650983 / 3301966 : ℚ) < 6513 / 33026
      ∧ (6513 / 33026 : ℚ) - 650983 / 3301966
          = 1585000 / 27262682279 := by
  norm_num

/-- The landed Gamma/route arithmetic of both rungs,
combined: mu500 Gamma form below 1.53540 and below the
mu495 form; mu500 route above 0.19720 and above the
mu495 route. Conditional forms only, as in the imports. -/
theorem rung_compare :
    (10000 / 6513 : ℚ) < 153540 / 100000
      ∧ (10000 / 6513 : ℚ) < 1000000 / 650983
      ∧ (19720 / 100000 : ℚ) < 6513 / 33026
      ∧ (650983 / 3301966 : ℚ) < 6513 / 33026 := by
  have h500 := SplitMu500.gamma_route_arith
  have h495 := SplitMu495.gamma_route_arith
  refine ⟨h500.2.2.1, ?_, h500.2.2.2.2.2.1, ?_⟩ <;> norm_num

#print axioms improvement_arith
#print axioms rung_compare

end SplitMu500Improvement
