import Mathlib
import Collatz.Community.Ledger.SplitMu510CoverageCheck

/-! [lean-g] Stage of lean-fbbf873c0277 (SplitMu510 coverage successor
of lean-647421c29819): integer phi identification for ALL codes.
phiBin b is the landed dictionary grid value divided by 200, so
50 times that grid value is exactly the /10000-grid integer phi
value the finite checker uses. This discharges the hcode/hland
identification hypotheses of SplitMu510CoverageCheck for every
code/land pair, with no per-code table lookup. It does NOT
discharge the finite check itself: coverage, return-to-bin,
actual score/S/land identification and Gamma/persistence are
NOT established here. -/

namespace CollatzConjecture.SplitMu510PhiInt

open CollatzConjecture.SplitMu510PhiTable
open CollatzConjecture.SplitMu510CoverageCheck

/-- Integer /10000-grid phi value at bin b: 50 times the landed
dictionary grid value (default 0 outside the table), matching
phiBin b = grid / 200. -/
def phiInt (b : ℕ) : ℤ :=
  50 * (phiIndexList[b]?.bind fun i =>
    CollatzConjecture.SplitMu510PhiDictionary.phiGridDict[i]?).getD 0

/-- The concrete phiBin is exactly phiInt / 10000 for every bin,
discharging the identification hypotheses of the checker
equivalence in SplitMu510CoverageCheck. -/
theorem phiBin_eq_phiInt_div (b : ℕ) :
    phiBin b = (phiInt b : ℚ) / 10000 := by
  unfold phiBin phiInt
  push_cast
  ring

/-- Integer phi bounds, from the landed phiBin_bounds. -/
theorem phiInt_bounds (b : ℕ) :
    -168650 ≤ phiInt b ∧ phiInt b ≤ 93600 := by
  obtain ⟨h1, h2⟩ := phiBin_bounds b
  rw [phiBin_eq_phiInt_div] at h1 h2
  have h1' : (-168650 : ℚ) ≤ (phiInt b : ℚ) := by linarith
  have h2' : (phiInt b : ℚ) ≤ 93600 := by linarith
  constructor
  · exact_mod_cast h1'
  · exact_mod_cast h2' 

/-- Checker consumer with identification discharged: an integer
checker inequality at the concrete phiInt values gives the
rational per-return inequality for the concrete phiBin table. -/
theorem per_return_of_checker_int {code land A S : ℕ}
    (h : checkerIneq (phiInt code) (phiInt land) A S) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin code ≤ 0 :=
  per_return_of_checker (phiBin_eq_phiInt_div code)
    (phiBin_eq_phiInt_div land) h

/-- Converse with identification discharged: the rational
per-return inequality implies the integer checker inequality at
the concrete phiInt values. -/
theorem checker_int_of_per_return {code land A S : ℕ}
    (h : (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin code ≤ 0) :
    checkerIneq (phiInt code) (phiInt land) A S :=
  checker_of_per_return (phiBin_eq_phiInt_div code)
    (phiBin_eq_phiInt_div land) h

end CollatzConjecture.SplitMu510PhiInt
