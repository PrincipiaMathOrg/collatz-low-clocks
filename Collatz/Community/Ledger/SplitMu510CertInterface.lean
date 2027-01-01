import Mathlib
import Collatz.Community.Ledger.SplitMu510CoverageFinal

/-! [lean-g] Stage of lean-fbbf873c0277 (SplitMu510 coverage successor
of lean-647421c29819): threshold-certificate interface. A finite
certificate shard for non-deep codes will produce, per code, a
threshold bound thr code together with a proof that every actual
land bin for that code has phiInt at most thr code, and that
thr code is at most phiInt code minus the word value. This file
proves that such data discharges exactly the hchecker hypothesis
of SplitMu510CoverageFinal, in per-return and telescope form, and
records the blocker contrapositive. It does NOT produce the
certificate data: the finite non-deep check, return-to-bin and
actual score/S/land identification, and Gamma/persistence are NOT
established here. -/

namespace CollatzConjecture.SplitMu510CertInterface

open CollatzConjecture.SplitMu510CoverageAssembly
open CollatzConjecture.SplitMu510CoverageCheck
open CollatzConjecture.SplitMu510PhiInt
open CollatzConjecture.SplitMu510CoverageFinal

/-- One threshold bound discharges the integer checker inequality
for a fixed return triple. -/
theorem checker_of_threshold_le {code land A S : ℕ} {T : ℤ}
    (hland : phiInt land ≤ T)
    (hT : T ≤ phiInt code - wordValue A S) :
    checkerIneq (phiInt code) (phiInt land) A S :=
  checkerIneq_of_phiLand_le hland hT

/-- Per-code threshold table form: if the land phiInt is at most
the table entry for the code and the table entry is at most the
checker threshold, the checker inequality holds. -/
theorem checker_of_threshold_table {thr : ℕ → ℤ} {code land A S : ℕ}
    (hland : phiInt land ≤ thr code)
    (hT : thr code ≤ phiInt code - wordValue A S) :
    checkerIneq (phiInt code) (phiInt land) A S :=
  checker_of_threshold_le hland hT

/-- Blocker contrapositive: a failing checker inequality forces
the land phiInt strictly above the checker threshold, so a
certificate shard only has to rule out land bins above its
threshold table entry. -/
theorem threshold_lt_of_not_checker {code land A S : ℕ}
    (h : ¬ checkerIneq (phiInt code) (phiInt land) A S) :
    phiInt code - wordValue A S < phiInt land := by
  rw [checker_int_iff_threshold] at h
  omega

/-- Telescope consumer for threshold-table certificate data: a
return sequence whose non-deep steps carry land/threshold bounds
as above satisfies the telescope sum bound. Identifying an actual
orbit's returns with such a sequence and producing the table data
remain the coverage obligation, not claimed here. -/
theorem telescope_of_threshold_sequence {k : ℕ} (A S idx : ℕ → ℕ)
    (thr : ℕ → ℤ)
    (hA : ∀ i, i < k → A i ∈ Finset.range 26)
    (hS : ∀ i, i < k → S i ∈ Finset.Icc 8 25)
    (hdeep : ∀ i, i < k → idx i ∈ deepCodes →
      25 * (A i : ℤ) - 6 * (S i : ℤ) ≤
        CollatzConjecture.SplitMu510DeepAllFinal.deepThreshold (idx i))
    (hland : ∀ i, i < k → idx i ∉ deepCodes →
      phiInt (idx (i + 1)) ≤ thr (idx i))
    (hT : ∀ i, i < k → idx i ∉ deepCodes →
      thr (idx i) ≤ phiInt (idx i) - wordValue (A i) (S i)) :
    (∑ i ∈ Finset.range k,
      ((25 * (A i : ℚ) - 6 * (S i : ℚ)) + (51 / 100) * (S i : ℚ)))
      ≤ 1049 / 40 :=
  telescope_of_checker_sequence A S idx hA hS hdeep
    (fun i hi hc => checker_of_threshold_table (hland i hi hc)
      (hT i hi hc))

end CollatzConjecture.SplitMu510CertInterface
