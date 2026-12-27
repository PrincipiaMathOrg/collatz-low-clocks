import Mathlib
import Collatz.Community.Ledger.ThrDDiffs
import Collatz.Community.Ledger.ThrDBetaBlocks
import Collatz.Community.Ledger.ThrDBetaPartners
import Collatz.Community.Ledger.ThrDBetaDiffs

/-! [lean-c] Stage 24 draft for lean-18a4a177c455: D_M
identification.  The ACDE(m=r) partner has counts
(a',g',d',e') = (0, g+a, d-a, e+a) (needs a ≤ d), and its diff
against CDEA(s) is exactly D_M with X=(1/2)^a, Y=(1/2)^g,
V=(3/2)^e, W=V*U, U=(3/2)^d, P=(3/2)^a.  Exact polynomial
identity modulo (3/2)^a*(3/2)^(d-a)=(3/2)^d (sympy-verified).
Case dispatch / hcase analysis is a later stage, NOT claimed. -/

namespace CollatzConjecture.ThrDDmIdent

open CollatzConjecture.ThrDDiffs
open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDBetaPartners
open CollatzConjecture.ThrDBetaDiffs

theorem acde_mr_sub_cdea_eq_DM (g d e a : ℕ) (c : ℝ) (had : a ≤ d) :
    betaE (e + a) (betaD (d - a) c (betaC (g + a) c (betaA 0 0)))
      - betaA a (betaE e (betaD d c (betaC g c 0)))
      = DM ((1 / 2 : ℝ) ^ a) ((3 / 2) ^ e)
          ((3 / 2) ^ e * (3 / 2) ^ d) ((3 / 2) ^ a) c := by
  have hU : (3 / 2 : ℝ) ^ a * (3 / 2) ^ (d - a) = (3 / 2) ^ d := by
    rw [← pow_add, Nat.add_sub_cancel' had]
  rw [betaACDE_closed, betaCDEA_expanded, pow_add, pow_add]
  unfold DM
  linear_combination
    (-(3 / 2 : ℝ) ^ e * c * ((1 / 2) ^ a * (1 / 2) ^ g - 2)) * hU

/-- Hence D_M ≥ 0 gives ACDE(m=r) ≥ CDEA(s) when a ≤ d. -/
theorem acde_mr_ge_cdea_of_DM_nonneg (g d e a : ℕ) (c : ℝ)
    (had : a ≤ d)
    (h : 0 ≤ DM ((1 / 2 : ℝ) ^ a) ((3 / 2) ^ e)
          ((3 / 2) ^ e * (3 / 2) ^ d) ((3 / 2) ^ a) c) :
    betaA a (betaE e (betaD d c (betaC g c 0)))
      ≤ betaE (e + a) (betaD (d - a) c (betaC (g + a) c (betaA 0 0))) := by
  have hid := acde_mr_sub_cdea_eq_DM g d e a c had
  linarith [hid, h]

end CollatzConjecture.ThrDDmIdent
