import Mathlib
import Collatz.Community.Ledger.SplitMu510CoverageAssembly

/-! [lean-g] Stage of lean-fbbf873c0277 (SplitMu510 coverage successor
of lean-647421c29819): checker-inequality packaging. The finite
checker (audit/verify_thinking_b_mu510.py) verifies, per start and
candidate lift, the integer inequality
  10000*(25*A - 6*S) + 5100*S + phiLand - phiCode <= 0
with phi values on the /10000 grid. This file proves that integer
form is exactly the rational per-return inequality used by
SplitMu510CoverageAssembly, in threshold form
  phiLand <= phiCode - wordValue A S
(the bucket-pruning form: any land bin whose phi is at most the
threshold passes for that word), and packages it with the landed
deep-code case. It does NOT discharge the finite check itself:
coverage, return-to-bin, actual score/S/land identification and
Gamma/persistence are NOT established here. -/

namespace CollatzConjecture.SplitMu510CoverageCheck

open CollatzConjecture.SplitMu510PhiTable
open CollatzConjecture.SplitMu510CoverageAssembly

/-- Integer word value of a return word with A tripling steps in
S total steps, scaled by 10000: 10000*(25*A - 6*S) + 5100*S. -/
def wordValue (A S : ℕ) : ℤ :=
  10000 * (25 * (A : ℤ) - 6 * (S : ℤ)) + 5100 * (S : ℤ)

/-- The finite checker's integer inequality for one start/lift,
with phiCode/phiLand the /10000-grid phi values of the start and
land bins. -/
def checkerIneq (phiCode phiLand : ℤ) (A S : ℕ) : Prop :=
  wordValue A S + phiLand - phiCode ≤ 0

/-- Threshold form: the checker inequality holds iff the land phi
is at most the start phi minus the word value. This is the form
the checker's phi-bucket pruning uses. -/
theorem checkerIneq_iff_threshold (phiCode phiLand : ℤ) (A S : ℕ) :
    checkerIneq phiCode phiLand A S ↔
      phiLand ≤ phiCode - wordValue A S := by
  unfold checkerIneq
  omega

/-- Bucket-pruning form: if every land bin under consideration has
phi at most T and T is at most the threshold, the checker
inequality holds for that word without enumerating lifts. -/
theorem checkerIneq_of_phiLand_le {phiCode phiLand T : ℤ} {A S : ℕ}
    (hland : phiLand ≤ T) (hT : T ≤ phiCode - wordValue A S) :
    checkerIneq phiCode phiLand A S := by
  rw [checkerIneq_iff_threshold]
  omega

/-- The integer checker inequality is exactly the rational
per-return inequality of SplitMu510CoverageAssembly, once the
concrete phiBin values are identified with their /10000-grid
integer values. -/
theorem per_return_of_checker {code land A S : ℕ}
    {phiCode phiLand : ℤ}
    (hcode : phiBin code = (phiCode : ℚ) / 10000)
    (hland : phiBin land = (phiLand : ℚ) / 10000)
    (h : checkerIneq phiCode phiLand A S) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin code ≤ 0 := by
  unfold checkerIneq at h
  have hq : ((wordValue A S + phiLand - phiCode : ℤ) : ℚ) ≤ 0 := by
    exact_mod_cast h
  have heq : (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
        + phiBin land - phiBin code
      = ((wordValue A S + phiLand - phiCode : ℤ) : ℚ) / 10000 := by
    rw [hcode, hland]
    unfold wordValue
    push_cast
    ring
  rw [heq]
  exact div_nonpos_of_nonpos_of_nonneg hq (by norm_num)

/-- Converse: the rational per-return inequality implies the
integer checker inequality under the same phi identification, so
the finite check loses nothing by working in integers. -/
theorem checker_of_per_return {code land A S : ℕ}
    {phiCode phiLand : ℤ}
    (hcode : phiBin code = (phiCode : ℚ) / 10000)
    (hland : phiBin land = (phiLand : ℚ) / 10000)
    (h : (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin code ≤ 0) :
    checkerIneq phiCode phiLand A S := by
  have heq : (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
        + phiBin land - phiBin code
      = ((wordValue A S + phiLand - phiCode : ℤ) : ℚ) / 10000 := by
    rw [hcode, hland]
    unfold wordValue
    push_cast
    ring
  rw [heq] at h
  have hq : ((wordValue A S + phiLand - phiCode : ℤ) : ℚ) ≤ 0 := by
    by_contra hc
    push_neg at hc
    have hpos : (0 : ℚ) <
        ((wordValue A S + phiLand - phiCode : ℤ) : ℚ) / 10000 :=
      div_pos hc (by norm_num)
    linarith
  unfold checkerIneq
  exact_mod_cast hq

/-- Assembly consumer: deep codes by the landed analytic bound,
non-deep codes by a discharged integer checker inequality for the
specific return triple. The remaining obligation is exactly to
produce, for each actual non-deep return, the word and land bin
satisfying checkerIneq with the concrete phi identification;
that finite check and the return identification are not claimed
here. -/
theorem per_return_all_codes_of_checker (code land A S : ℕ)
    {phiCode phiLand : ℤ}
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hdeep : code ∈ deepCodes →
      25 * (A : ℤ) - 6 * (S : ℤ) ≤
        CollatzConjecture.SplitMu510DeepAllFinal.deepThreshold code)
    (hcode : phiBin code = (phiCode : ℚ) / 10000)
    (hland : phiBin land = (phiLand : ℚ) / 10000)
    (hchecker : code ∉ deepCodes →
      checkerIneq phiCode phiLand A S) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin code ≤ 0 :=
  per_return_all_codes code land A S hA hS hdeep
    (fun hc => per_return_of_checker hcode hland (hchecker hc))

end CollatzConjecture.SplitMu510CoverageCheck
