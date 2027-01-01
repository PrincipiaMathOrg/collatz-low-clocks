import Mathlib
import Collatz.Community.Ledger.SplitMu510CertInterface

/-! [lean-g] Stage of lean-fbbf873c0277 (SplitMu510 coverage successor
of lean-647421c29819): adaptive word-choice packaging. The finite
checker verifies, per start residue and candidate lift, that SOME
return word (A tripling steps in S total steps, 8 <= S <= 25)
satisfies the integer checker inequality for its land bin; the
return time is chosen adaptively, not fixed in advance. This file
proves that such per-step existential word data yields concrete
A/S sequences satisfying the telescope sum bound of
SplitMu510CoverageFinal. It does NOT produce the word data:
coverage of actual orbits by the word set, return-to-bin and
actual score/S/land identification, the finite non-deep check,
and Gamma/persistence are NOT established here. -/

namespace CollatzConjecture.SplitMu510WordChoice

open CollatzConjecture.SplitMu510PhiTable
open CollatzConjecture.SplitMu510CoverageAssembly
open CollatzConjecture.SplitMu510CoverageCheck
open CollatzConjecture.SplitMu510PhiInt
open CollatzConjecture.SplitMu510CoverageFinal

/-- One adaptively chosen return word: existential A/S data for a
single code-to-land step yields a word satisfying the rational
per-return inequality. -/
theorem per_return_of_exists_word {code land : ℕ}
    (h : ∃ A S : ℕ, A ∈ Finset.range 26 ∧ S ∈ Finset.Icc 8 25 ∧
      (code ∈ deepCodes →
        25 * (A : ℤ) - 6 * (S : ℤ) ≤
          CollatzConjecture.SplitMu510DeepAllFinal.deepThreshold code) ∧
      (code ∉ deepCodes →
        checkerIneq (phiInt code) (phiInt land) A S)) :
    ∃ A S : ℕ, A ∈ Finset.range 26 ∧ S ∈ Finset.Icc 8 25 ∧
      (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
        + phiBin land - phiBin code ≤ 0 := by
  obtain ⟨A, S, hA, hS, hdeep, hchecker⟩ := h
  exact ⟨A, S, hA, hS,
    per_return_all_codes_int code land A S hA hS hdeep hchecker⟩

/-- Adaptive word choice along a return sequence: if every step
admits some return word (deep-threshold or integer-checker
discharged), then there are concrete A/S sequences, step by step
admissible, whose telescope sum is at most 1049/40. Identifying
an actual orbit's returns and producing the per-step words remain
the coverage obligation, not claimed here. -/
theorem exists_telescope_of_forall_exists_word {k : ℕ} (idx : ℕ → ℕ)
    (h : ∀ i : ℕ, ∃ A S : ℕ, i < k →
      A ∈ Finset.range 26 ∧ S ∈ Finset.Icc 8 25 ∧
      (idx i ∈ deepCodes →
        25 * (A : ℤ) - 6 * (S : ℤ) ≤
          CollatzConjecture.SplitMu510DeepAllFinal.deepThreshold
            (idx i)) ∧
      (idx i ∉ deepCodes →
        checkerIneq (phiInt (idx i)) (phiInt (idx (i + 1))) A S)) :
    ∃ A S : ℕ → ℕ,
      (∀ i, i < k → A i ∈ Finset.range 26) ∧
      (∀ i, i < k → S i ∈ Finset.Icc 8 25) ∧
      (∑ i ∈ Finset.range k,
        ((25 * (A i : ℚ) - 6 * (S i : ℚ)) + (51 / 100) * (S i : ℚ)))
        ≤ 1049 / 40 := by
  choose A S hAS using h
  refine ⟨A, S, fun i hi => (hAS i hi).1, fun i hi => (hAS i hi).2.1, ?_⟩
  exact telescope_of_checker_sequence A S idx
    (fun i hi => (hAS i hi).1) (fun i hi => (hAS i hi).2.1)
    (fun i hi => (hAS i hi).2.2.1) (fun i hi => (hAS i hi).2.2.2)

end CollatzConjecture.SplitMu510WordChoice
