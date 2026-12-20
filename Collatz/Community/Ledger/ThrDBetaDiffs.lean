import Mathlib
import Collatz.Community.Ledger.ThrDBetaBlocks
import Collatz.Community.Ledger.ThrDBetaPartners

/-! [lean-c] Stage 11 draft for lean-18a4a177c455: expanded CDEA
closed form and partner-minus-CDEA diffs, factored where the
factorization is exact.  Identification with DA/DD/DM scalings and
case dispatch are later stages, NOT claimed here. -/

namespace CollatzConjecture.ThrDBetaDiffs

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDBetaPartners

theorem betaCDEA_expanded (g d e a : ℕ) (c : ℝ) :
    betaA a (betaE e (betaD d c (betaC g c 0)))
      = - (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ e * (1 / 2) ^ g * c
        + 2 * (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ e * c
        - (1 / 2 : ℝ) ^ a * (3 / 2) ^ e * c
        - 2 * (1 / 2 : ℝ) ^ a * (3 / 2) ^ e
        + 4 * (1 / 2 : ℝ) ^ a - 2 := by
  rw [betaA_closed, betaE_closed, betaD_closed, betaC_closed]
  ring

theorem acde_sub_cdea (g d e a : ℕ) (c : ℝ) :
    betaE e (betaD d c (betaC g c (betaA a 0)))
      - betaA a (betaE e (betaD d c (betaC g c 0)))
      = ((1 / 2 : ℝ) ^ a - 1)
        * ((3 / 2 : ℝ) ^ d * (3 / 2) ^ e * (1 / 2) ^ g * c
          + 2 * (3 / 2 : ℝ) ^ d * (3 / 2) ^ e * (1 / 2) ^ g
          - 2 * (3 / 2 : ℝ) ^ d * (3 / 2) ^ e * c
          + (3 / 2 : ℝ) ^ e * c + 2 * (3 / 2 : ℝ) ^ e - 4) := by
  rw [betaACDE_closed, betaCDEA_expanded]
  ring

theorem deac_sub_cdea (g d e a : ℕ) (c : ℝ) :
    betaC g c (betaA a (betaE e (betaD d c 0)))
      - betaA a (betaE e (betaD d c (betaC g c 0)))
      = ((1 / 2 : ℝ) ^ g - 1)
        * (2 * (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ e * c
          - (1 / 2 : ℝ) ^ a * (3 / 2) ^ e * c
          - 2 * (1 / 2 : ℝ) ^ a * (3 / 2) ^ e
          + 4 * (1 / 2 : ℝ) ^ a - c - 2) := by
  rw [betaDEAC_closed, betaCDEA_expanded]
  ring

theorem eacd_sub_cdea (g d e a : ℕ) (c : ℝ) :
    betaD d c (betaC g c (betaA a (betaE e 0)))
      - betaA a (betaE e (betaD d c (betaC g c 0)))
      = (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ e * (1 / 2) ^ g * c
        - 2 * (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ e * (1 / 2) ^ g
        - 2 * (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ e * c
        + 4 * (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (1 / 2) ^ g
        + (1 / 2 : ℝ) ^ a * (3 / 2) ^ e * c
        + 2 * (1 / 2 : ℝ) ^ a * (3 / 2) ^ e
        - 4 * (1 / 2 : ℝ) ^ a
        - (3 / 2 : ℝ) ^ d * (1 / 2) ^ g * c
        - 2 * (3 / 2 : ℝ) ^ d * (1 / 2) ^ g
        + 2 * (3 / 2 : ℝ) ^ d * c - c + 2 := by
  rw [betaEACD_closed, betaCDEA_expanded]
  ring

end CollatzConjecture.ThrDBetaDiffs
