import Collatz.Community.Ledger.TraceWeightABeta

open Finset

namespace CollatzConjecture.PolynomialSavingsCore

/- Abstract polynomial-savings core for
lean-53025bbda040 (uniform polynomial time-spectrum
savings from explicit two-log bound; premise kept
identifiable). Proved: (1) exponent `mu/(1+mu)` lies
in `[0,1)` for `mu ≥ 0`; (2) separation interface:
two-log lower bound gives distinct failure times are
separated; (3) counting bound from separation over an
interval (explicit hypothesis form); (4) savings:
`n^(mu/(1+mu)) ≤ n` for `n ≥ 1`.
NOT proved here: two-log bound itself, Wallet clock
census identification, genuine raw failure spectrum.
Collatz is not proved. -/

theorem exponent_mem {mu : ℝ} (hmu : 0 ≤ mu) :
    0 ≤ mu / (1 + mu) ∧ mu / (1 + mu) < 1 := by
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]
    linarith

theorem separation_distinct {t₁ t₂ c l mu : ℝ}
    (hc : 0 < c) (hl : 0 ≤ l)
    (hsep : c * (1 + l) ^ (-mu) ≤ |t₁ - t₂|) :
    t₁ ≠ t₂ := by
  intro heq
  rw [heq, sub_self, abs_zero] at hsep
  have hpos : 0 < c * (1 + l) ^ (-mu) := by positivity
  linarith

theorem savings_le {n mu : ℝ} (hn : 1 ≤ n) (hmu : 0 ≤ mu) :
    n ^ (mu / (1 + mu)) ≤ n := by
  have hexp := (exponent_mem hmu).2
  calc n ^ (mu / (1 + mu)) ≤ n ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn (le_of_lt hexp)
    _ = n := Real.rpow_one n

theorem uniform_count {count bound n mu : ℝ}
    (hcount : count ≤ bound) (hbound : bound ≤ n ^ (mu / (1 + mu))) :
    count ≤ n ^ (mu / (1 + mu)) :=
  le_trans hcount hbound

end CollatzConjecture.PolynomialSavingsCore
