import Mathlib
import Collatz.Community.Ledger.ThrDBetaBlocks

/-! [lean-c] Stage 10 draft for lean-18a4a177c455: partner block
closed forms ACDE / DEAC / EACD from v0 = 0, same counts
(a,g,d,e) as CDEA.  Diff identification with DA/DD/DM and case
dispatch are later stages, NOT claimed here. -/

namespace CollatzConjecture.ThrDBetaPartners

open CollatzConjecture.ThrDBetaBlocks

theorem betaACDE_closed (g d e a : ℕ) (c : ℝ) :
    betaE e (betaD d c (betaC g c (betaA a 0)))
      = 2 * (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ e * (1 / 2) ^ g
        - (3 / 2 : ℝ) ^ d * (3 / 2) ^ e * (1 / 2) ^ g * c
        - 2 * (3 / 2 : ℝ) ^ d * (3 / 2) ^ e * (1 / 2) ^ g
        + 2 * (3 / 2 : ℝ) ^ d * (3 / 2) ^ e * c
        - (3 / 2 : ℝ) ^ e * c - 2 * (3 / 2 : ℝ) ^ e + 2 := by
  rw [betaE_closed, betaD_closed, betaC_closed, betaA_closed]
  ring

theorem betaDEAC_closed (g d e a : ℕ) (c : ℝ) :
    betaC g c (betaA a (betaE e (betaD d c 0)))
      = (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ e * (1 / 2) ^ g * c
        - (1 / 2 : ℝ) ^ a * (3 / 2) ^ e * (1 / 2) ^ g * c
        - 2 * (1 / 2 : ℝ) ^ a * (3 / 2) ^ e * (1 / 2) ^ g
        + 4 * (1 / 2 : ℝ) ^ a * (1 / 2) ^ g
        - (1 / 2 : ℝ) ^ g * c - 2 * (1 / 2 : ℝ) ^ g + c := by
  rw [betaC_closed, betaA_closed, betaE_closed, betaD_closed]
  ring

theorem betaEACD_closed (g d e a : ℕ) (c : ℝ) :
    betaD d c (betaC g c (betaA a (betaE e 0)))
      = -2 * (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ e * (1 / 2) ^ g
        + 4 * (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (1 / 2) ^ g
        - (3 / 2 : ℝ) ^ d * (1 / 2) ^ g * c
        - 2 * (3 / 2 : ℝ) ^ d * (1 / 2) ^ g
        + 2 * (3 / 2 : ℝ) ^ d * c - c := by
  rw [betaD_closed, betaC_closed, betaA_closed, betaE_closed]
  ring

end CollatzConjecture.ThrDBetaPartners
