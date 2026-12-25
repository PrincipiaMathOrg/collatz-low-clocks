import Mathlib
import Collatz.Community.Ledger.ThrDDiffs
import Collatz.Community.Ledger.ThrDBetaBlocks
import Collatz.Community.Ledger.ThrDBetaDiffs
import Collatz.Community.Ledger.ThrDIdent

/-! [lean-c] Stage 17 draft for lean-18a4a177c455: boundary cases.
a = 0 gives D_A = 0, hence ACDE(s) = CDEA(s) (paper: a=0 done);
g = 0 gives D_D = 0, hence DEAC(s) = CDEA(s).  Case dispatch and
thr_D identification are later stages, NOT claimed here. -/

namespace CollatzConjecture.ThrDBoundary

open CollatzConjecture.ThrDDiffs
open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDIdent

theorem acde_eq_cdea_of_a_zero (g d e : ℕ) (c : ℝ) :
    betaE e (betaD d c (betaC g c (betaA 0 0)))
      = betaA 0 (betaE e (betaD d c (betaC g c 0))) := by
  have hid := acde_eq_DA g d e 0 c
  simp [DA] at hid
  linarith [hid]

theorem deac_eq_cdea_of_g_zero (d e a : ℕ) (c : ℝ) :
    betaC 0 c (betaA a (betaE e (betaD d c 0)))
      = betaA a (betaE e (betaD d c (betaC 0 c 0))) := by
  have hid := deac_eq_DD 0 d e a c
  simp [DD] at hid
  linarith [hid]

end CollatzConjecture.ThrDBoundary
