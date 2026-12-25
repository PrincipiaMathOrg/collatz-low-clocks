import Mathlib
import Collatz.Community.Ledger.ThrDBetaBlocks
import Collatz.Community.Ledger.ThrDBetaPartners
import Collatz.Community.Ledger.ThrDBetaDiffs

/-! [lean-c] Stage 15 draft for lean-18a4a177c455: factored form of
the EACD(s) minus CDEA(s) diff.  With X=(1/2)^a, Y=(1/2)^g,
V=(3/2)^e, U=(3/2)^d the diff is affine in c with
const = -2*(U*Y-1)*(V*X-2*X+1), slope = (V*X-1)*(U*Y-2*U+1)
(exact polynomial identity, sympy-verified).  This is NOT the D_M
diff (that is ACDE(m=r), stage 4); case dispatch is a later stage,
NOT claimed here. -/

namespace CollatzConjecture.ThrDEacdDiff

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDBetaDiffs

theorem eacd_sub_cdea_factored (g d e a : ℕ) (c : ℝ) :
    betaD d c (betaC g c (betaA a (betaE e 0)))
      - betaA a (betaE e (betaD d c (betaC g c 0)))
      = -2 * ((3 / 2 : ℝ) ^ d * (1 / 2) ^ g - 1)
          * ((3 / 2 : ℝ) ^ e * (1 / 2) ^ a - 2 * (1 / 2) ^ a + 1)
        + c * (((3 / 2 : ℝ) ^ e * (1 / 2) ^ a - 1)
          * ((3 / 2 : ℝ) ^ d * (1 / 2) ^ g - 2 * (3 / 2) ^ d + 1)) := by
  rw [eacd_sub_cdea]
  ring

/-- Sign criterion: if both the constant term and the slope term are
nonnegative (e.g. U*Y ≤ 1, V*X-2*X+1 ≥ 0, slope ≥ 0, c ≥ 0 in the
factored coordinates), then EACD(s) ≥ CDEA(s). -/
theorem eacd_ge_cdea_of_nonneg (g d e a : ℕ) (c : ℝ)
    (hconst : 0 ≤ -2 * ((3 / 2 : ℝ) ^ d * (1 / 2) ^ g - 1)
          * ((3 / 2 : ℝ) ^ e * (1 / 2) ^ a - 2 * (1 / 2) ^ a + 1))
    (hslope : 0 ≤ c * (((3 / 2 : ℝ) ^ e * (1 / 2) ^ a - 1)
          * ((3 / 2 : ℝ) ^ d * (1 / 2) ^ g - 2 * (3 / 2) ^ d + 1))) :
    betaA a (betaE e (betaD d c (betaC g c 0)))
      ≤ betaD d c (betaC g c (betaA a (betaE e 0))) := by
  have h := eacd_sub_cdea_factored g d e a c
  linarith [h, hconst, hslope]

end CollatzConjecture.ThrDEacdDiff
