import Mathlib
import Collatz.Community.Ledger.JensenDispersionCells

namespace CollatzConjecture.JensenDispersionCells

/-! Frontier thresholds for the Jensen dispersion spec (n-d4d0260958,
n-80201cec72): if the measured coarse minimum `EminSpec = 0.006788`
is paid by a share `q ≥ 0` of cells at rate at most `Rmax - Bspec`
with `Bspec = 0.016518`, then `q` has an exact rational floor that
depends only on the cap on `Rmax`.

`EminSpec` and `Bspec` are census-estimate constants from the landed
`JensenDispersionCells` file, taken as hypotheses here; neither is
proved in this file.  Partial conditional arithmetic only: uniform
gamma, StepOnS, both row-314 callbacks, ChartAsk and Period remain
open; Collatz is not proved or close. -/

/-- Generic frontier step: from `EminSpec ≤ q * (Rmax - Bspec)`,
`0 ≤ q` and `Rmax ≤ cap`, the share `q` is at least
`EminSpec / (cap - Bspec)` whenever `Bspec < cap`. -/
theorem q_ge_of_Rmax_le {q Rmax cap : ℝ}
    (hq : 0 ≤ q) (hcap : Bspec < cap) (hR : Rmax ≤ cap)
    (hpay : EminSpec ≤ q * (Rmax - Bspec)) :
    EminSpec / (cap - Bspec) ≤ q := by
  have hle : q * (Rmax - Bspec) ≤ q * (cap - Bspec) :=
    mul_le_mul_of_nonneg_left (by linarith) hq
  have hpos : 0 < cap - Bspec := by linarith
  rw [div_le_iff₀ hpos]
  linarith [hpay, hle]

/-- Frontier threshold at `Rmax ≤ 0.20`: the paying share is at
least `3.69%`.  (The delegated 3.70% is false as stated:
`6788 / 183482 = 0.036995... < 0.037`; 3.69% is the correct
two-decimal floor.  Exact check: `6788 / 183482 ≥ 369 / 10000`.) -/
theorem q_ge_037_of_Rmax_le_020 {q Rmax : ℝ}
    (hq : 0 ≤ q) (hR : Rmax ≤ 20 / 100)
    (hpay : EminSpec ≤ q * (Rmax - Bspec)) :
    369 / 10000 ≤ q := by
  have h := q_ge_of_Rmax_le hq (cap := 20 / 100)
    (by unfold Bspec; norm_num) hR hpay
  have hnum : (369 : ℝ) / 10000 ≤ EminSpec / (20 / 100 - Bspec) := by
    unfold EminSpec Bspec; norm_num
  linarith

/-- Frontier threshold at `Rmax ≤ 0.30`: the paying share is at
least `2.39%`.  Exact check: `6788 / 283482 ≥ 239 / 10000`. -/
theorem q_ge_0239_of_Rmax_le_030 {q Rmax : ℝ}
    (hq : 0 ≤ q) (hR : Rmax ≤ 30 / 100)
    (hpay : EminSpec ≤ q * (Rmax - Bspec)) :
    239 / 10000 ≤ q := by
  have h := q_ge_of_Rmax_le hq (cap := 30 / 100)
    (by unfold Bspec; norm_num) hR hpay
  have hnum : (239 : ℝ) / 10000 ≤ EminSpec / (30 / 100 - Bspec) := by
    unfold EminSpec Bspec; norm_num
  linarith

/-- Frontier threshold at `Rmax ≤ 0.50`: the paying share is at
least `1.40%`.  Exact check: `6788 / 483482 ≥ 14 / 1000`. -/
theorem q_ge_014_of_Rmax_le_050 {q Rmax : ℝ}
    (hq : 0 ≤ q) (hR : Rmax ≤ 50 / 100)
    (hpay : EminSpec ≤ q * (Rmax - Bspec)) :
    14 / 1000 ≤ q := by
  have h := q_ge_of_Rmax_le hq (cap := 50 / 100)
    (by unfold Bspec; norm_num) hR hpay
  have hnum : (14 : ℝ) / 1000 ≤ EminSpec / (50 / 100 - Bspec) := by
    unfold EminSpec Bspec; norm_num
  linarith

/-- The full decision-frontier table in one statement. -/
theorem frontier_thresholds {q Rmax : ℝ}
    (hq : 0 ≤ q) (hpay : EminSpec ≤ q * (Rmax - Bspec)) :
    (Rmax ≤ 20 / 100 → 369 / 10000 ≤ q) ∧
    (Rmax ≤ 30 / 100 → 239 / 10000 ≤ q) ∧
    (Rmax ≤ 50 / 100 → 14 / 1000 ≤ q) :=
  ⟨fun hR => q_ge_037_of_Rmax_le_020 hq hR hpay,
   fun hR => q_ge_0239_of_Rmax_le_030 hq hR hpay,
   fun hR => q_ge_014_of_Rmax_le_050 hq hR hpay⟩

end CollatzConjecture.JensenDispersionCells
