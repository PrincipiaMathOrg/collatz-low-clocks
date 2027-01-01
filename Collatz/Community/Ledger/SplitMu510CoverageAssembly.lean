import Mathlib
import Collatz.Community.Ledger.SplitMu510PhiTable
import Collatz.Community.Ledger.SplitMu510DeepAllFinal

/-! [lean-g] Stage of lean-fbbf873c0277 (SplitMu510 coverage successor
of lean-647421c29819): coverage assembly packaging. The deep-code
per-return bound (landed SplitMu510DeepAllFinal) and the concrete
phiBin telescope (landed SplitMu510PhiTable) are assembled so that
the ONLY remaining instantiation obligation is the non-deep
listed/subclass finite check with actual Collatz score/S/land
identification, stated here as the explicit hypothesis hnondeep.
Coverage, return-to-bin, actual score/S/land identification and
Gamma/persistence are NOT established by this file. -/

namespace CollatzConjecture.SplitMu510CoverageAssembly

open CollatzConjecture.SplitMu510PhiTable
open CollatzConjecture.SplitMu510DeepAllFinal

/-- The 10 deep codes, handled analytically with margin -9/200. -/
def deepCodes : Finset ℕ := {0, 6, 7, 8, 9, 10, 11, 12, 46293, 46294}

/-- Deep-code per-return inequality in nonpositive form. -/
theorem deep_per_return_nonpos (code land A S : ℕ)
    (hcode : code ∈ deepCodes) (hA : A ∈ Finset.range 26)
    (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ deepThreshold code) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin code ≤ 0 :=
  le_trans (deep_final code land A S hcode hA hS hscore) (by norm_num)

/-- Per-return inequality for every code, assuming exactly the
remaining non-deep finite-check obligation as an explicit
hypothesis. The deep case is discharged by the landed analytic
bound; nothing about actual Collatz returns is claimed here. -/
theorem per_return_all_codes (code land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hdeep : code ∈ deepCodes →
      25 * (A : ℤ) - 6 * (S : ℤ) ≤ deepThreshold code)
    (hnondeep : code ∉ deepCodes →
      (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
        + phiBin land - phiBin code ≤ 0) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin code ≤ 0 := by
  by_cases hc : code ∈ deepCodes
  · exact deep_per_return_nonpos code land A S hc hA hS (hdeep hc)
  · exact hnondeep hc

/-- Telescope instantiation in score form: a sequence of returns
satisfying the per-return inequality at every step has total
score + (51/100) * S bounded by 1049/40, via the landed concrete
phiBin telescope. Identifying an actual orbit's returns with such
a sequence is the remaining coverage obligation, not claimed. -/
theorem telescope_of_per_return {k : ℕ} (A S idx : ℕ → ℕ)
    (hstep : ∀ i, i < k →
      (25 * (A i : ℚ) - 6 * (S i : ℚ)) + (51 / 100) * (S i : ℚ)
        + phiBin (idx (i + 1)) - phiBin (idx i) ≤ 0) :
    (∑ i ∈ Finset.range k,
      ((25 * (A i : ℚ) - 6 * (S i : ℚ)) + (51 / 100) * (S i : ℚ)))
      ≤ 1049 / 40 := by
  have h := telescope_phiBin (fun i => 25 * (A i : ℝ) - 6 * (S i : ℝ))
    (fun i => (S i : ℝ)) idx (by
      intro i hi
      have hq := hstep i hi
      have hr : (((25 * (A i : ℚ) - 6 * (S i : ℚ)) + (51 / 100) * (S i : ℚ)
          + phiBin (idx (i + 1)) - phiBin (idx i) : ℚ) : ℝ) ≤ 0 := by
        exact_mod_cast hq
      push_cast at hr
      linarith)
  have hcast : ((∑ i ∈ Finset.range k,
        ((25 * (A i : ℚ) - 6 * (S i : ℚ)) + (51 / 100) * (S i : ℚ)) : ℚ) : ℝ)
      = ∑ i ∈ Finset.range k,
        ((25 * (A i : ℝ) - 6 * (S i : ℝ)) + (51 / 100) * (S i : ℝ)) := by
    push_cast
    rfl
  have h2 : ((∑ i ∈ Finset.range k,
        ((25 * (A i : ℚ) - 6 * (S i : ℚ)) + (51 / 100) * (S i : ℚ)) : ℚ) : ℝ)
      ≤ ((1049 / 40 : ℚ) : ℝ) := by
    rw [hcast]
    push_cast
    exact h
  exact (Rat.cast_le (K := ℝ)).mp h2

end CollatzConjecture.SplitMu510CoverageAssembly
