import Mathlib
import Collatz.Community.Ledger.SplitMu510PhiInt

/-! [lean-g] Stage of lean-fbbf873c0277 (SplitMu510 coverage successor
of lean-647421c29819): final conditional assembly in integer checker
form. Deep codes are discharged by the landed analytic bound
(SplitMu510CoverageAssembly); non-deep codes are assumed exactly in
the form the finite certificate must produce, namely checkerIneq at
the concrete phiInt values (SplitMu510PhiInt discharges the phi
identification). The conclusion is the per-return inequality for
every code and its telescope sum bound. The finite non-deep check
itself, return-to-bin and actual score/S/land identification, and
Gamma/persistence are NOT established here. -/

namespace CollatzConjecture.SplitMu510CoverageFinal

open CollatzConjecture.SplitMu510PhiTable
open CollatzConjecture.SplitMu510CoverageAssembly
open CollatzConjecture.SplitMu510CoverageCheck
open CollatzConjecture.SplitMu510PhiInt

/-- Per-return inequality for every code, with the remaining
non-deep obligation stated exactly as the integer checker
inequality at concrete phiInt values. -/
theorem per_return_all_codes_int (code land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hdeep : code ∈ deepCodes →
      25 * (A : ℤ) - 6 * (S : ℤ) ≤
        CollatzConjecture.SplitMu510DeepAllFinal.deepThreshold code)
    (hchecker : code ∉ deepCodes →
      checkerIneq (phiInt code) (phiInt land) A S) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin code ≤ 0 :=
  per_return_all_codes code land A S hA hS hdeep
    (fun hc => per_return_of_checker_int (hchecker hc))

/-- Telescope bound for a return sequence whose every step is
either deep-threshold or discharged by the integer checker
inequality at concrete phiInt values. Identifying an actual
orbit's returns with such a sequence remains the coverage
obligation, not claimed here. -/
theorem telescope_of_checker_sequence {k : ℕ} (A S idx : ℕ → ℕ)
    (hA : ∀ i, i < k → A i ∈ Finset.range 26)
    (hS : ∀ i, i < k → S i ∈ Finset.Icc 8 25)
    (hdeep : ∀ i, i < k → idx i ∈ deepCodes →
      25 * (A i : ℤ) - 6 * (S i : ℤ) ≤
        CollatzConjecture.SplitMu510DeepAllFinal.deepThreshold (idx i))
    (hchecker : ∀ i, i < k → idx i ∉ deepCodes →
      checkerIneq (phiInt (idx i)) (phiInt (idx (i + 1))) (A i) (S i)) :
    (∑ i ∈ Finset.range k,
      ((25 * (A i : ℚ) - 6 * (S i : ℚ)) + (51 / 100) * (S i : ℚ)))
      ≤ 1049 / 40 :=
  telescope_of_per_return A S idx (fun i hi =>
    per_return_all_codes_int (idx i) (idx (i + 1)) (A i) (S i)
      (hA i hi) (hS i hi) (hdeep i hi) (hchecker i hi))

/-- Threshold reading of the non-deep obligation: a non-deep
return passes the integer checker form iff its land phiInt is at
most the start phiInt minus the word value, the bucket-pruning
form the finite certificate exploits. -/
theorem checker_int_iff_threshold (code land A S : ℕ) :
    checkerIneq (phiInt code) (phiInt land) A S ↔
      phiInt land ≤ phiInt code - wordValue A S :=
  checkerIneq_iff_threshold (phiInt code) (phiInt land) A S

end CollatzConjecture.SplitMu510CoverageFinal
