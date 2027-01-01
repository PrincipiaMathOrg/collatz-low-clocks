import Mathlib
import Collatz.Community.Ledger.SplitMu510PhiTable
import Collatz.Community.Ledger.SplitMu510DeepCodes

/-! [lean-g]
Stage of lean-647421c29819: deep-code per-return assembly.
Combines a landed deep-code integer bound with the concrete
phiBin upper bound and an explicit identification hypothesis
phiBin code = phiVal / 10000. Coverage, the return-to-bin map,
score/S/land identification for actual Collatz returns, and
Gamma/persistence are NOT established by this file; the
identification and score-form hypotheses are explicit. -/

namespace CollatzConjecture.SplitMu510DeepAssembly

open CollatzConjecture.SplitMu510PhiTable

/-- Generic deep-code assembly: integer deep bound (tight -450)
plus phiBin land upper bound 936/100 plus identification of
phiBin at the deep code gives the per-return inequality with
margin -9/200, for score of the form 25*A - 6*S. -/
theorem deep_per_return (code land A S : ℕ) (phiVal : ℤ)
    (hid : phiBin code = (phiVal : ℚ) / 10000)
    (hdeep : 10000 * (25 * (A : ℤ) - 6 * (S : ℤ)) + 5100 * (S : ℤ)
      + 93600 - phiVal ≤ -450) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin code ≤ -9 / 200 := by
  have hland : phiBin land ≤ 93600 / 10000 := (phiBin_bounds land).2
  have hdeepQ : (10000 : ℚ) * (25 * (A : ℚ) - 6 * (S : ℚ))
      + 5100 * (S : ℚ) + 93600 - (phiVal : ℚ) ≤ -450 := by
    exact_mod_cast hdeep
  rw [hid]
  linarith

end CollatzConjecture.SplitMu510DeepAssembly
