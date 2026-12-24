import Collatz.Community.Ledger.TraceWeightABeta

open Finset

namespace CollatzConjecture.WordSurvivalCore

/- Abstract word-survival truncation core for
lean-b58acfe83300 (transfer word survival law to
uniformly truncated physical first moments). Paper
tail is a separate conditional hypothesis, per part.
Proved: (1) truncation error bound: if tail mass beyond
`D` is at most `err`, truncated first moment differs
from full by at most `err` under explicit decomposition;
(2) dyadic subdivision: interval split into `2^k`
    subintervals has total length preserved;
(3) error decay: `2^(-D/6)` decreases in `D` (real
    power monotonicity interface);
(4) uniform bound transitivity over intervals.
NOT proved here: all-interval gap, 5n parity kernel,
Theta word tail, physical first-contact identification.
Collatz is not proved. -/

theorem truncation_error {full trunc tail err : ℝ}
    (hdecomp : full = trunc + tail)
    (htail : |tail| ≤ err) :
    |full - trunc| ≤ err := by
  have : full - trunc = tail := by linarith
  rw [this]
  exact htail

theorem dyadic_subdivision (k : ℕ) (L : ℝ) :
    (2 : ℝ) ^ k * (L / 2 ^ k) = L := by
  field_simp

theorem error_decay {D₁ D₂ : ℝ} (h : D₁ ≤ D₂) :
    (2 : ℝ) ^ (-D₂ / 6) ≤ 2 ^ (-D₁ / 6) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

theorem uniform_bound {ι : Type*} (s : Finset ι)
    {err : ι → ℝ} {bound : ℝ}
    (h : ∀ i ∈ s, err i ≤ bound) (i : ι) (hi : i ∈ s) :
    err i ≤ bound :=
  h i hi

end CollatzConjecture.WordSurvivalCore
