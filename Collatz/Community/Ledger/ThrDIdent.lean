import Mathlib
import Collatz.Community.Ledger.ThrDDiffs
import Collatz.Community.Ledger.ThrDBetaDiffs

/-! [lean-c] Stage 14 draft for lean-18a4a177c455: identification of
the ACDE and DEAC partner diffs with the abstract diffs DA and DD
under X=(1/2)^a, Y=(1/2)^g, V=(3/2)^e, U=(3/2)^d, W=V*U.  Exact
polynomial identities (sympy-verified).  The EACD/DM identification
and case dispatch are NOT claimed here. -/

namespace CollatzConjecture.ThrDIdent

open CollatzConjecture.ThrDDiffs
open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDBetaDiffs

theorem acde_eq_DA (g d e a : ℕ) (c : ℝ) :
    betaE e (betaD d c (betaC g c (betaA a 0)))
      - betaA a (betaE e (betaD d c (betaC g c 0)))
      = DA ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ g) ((3 / 2 : ℝ) ^ e)
          ((3 / 2 : ℝ) ^ e * (3 / 2 : ℝ) ^ d) c := by
  rw [acde_sub_cdea]
  unfold DA
  ring

theorem deac_eq_DD (g d e a : ℕ) (c : ℝ) :
    betaC g c (betaA a (betaE e (betaD d c 0)))
      - betaA a (betaE e (betaD d c (betaC g c 0)))
      = DD ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ g) ((3 / 2 : ℝ) ^ e)
          ((3 / 2 : ℝ) ^ d) c := by
  rw [deac_sub_cdea]
  unfold DD
  ring

end CollatzConjecture.ThrDIdent
