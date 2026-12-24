import Mathlib
import Collatz.Community.Ledger.ThrDDiffs
import Collatz.Community.Ledger.ThrDBetaBlocks
import Collatz.Community.Ledger.ThrDBetaDiffs
import Collatz.Community.Ledger.ThrDIdent
import Collatz.Community.Ledger.ThrDStage56
import Collatz.Community.Ledger.ThrDAssembly1
import Collatz.Community.Ledger.ThrDDmIdent

/-! [lean-c] Stage 25 draft for lean-18a4a177c455: dispatch.
The stage-56 suffices step, transported to beta coordinates via
stage 14/16: under its hypotheses, ACDE(s) ≥ CDEA(s) or
DEAC(s) ≥ CDEA(s) or D_M ≥ 0.  The D_M branch is resolved
to the ACDE(m=r) partner via stage 24 (a ≤ d, P=(3/2)^a); the
case analysis feeding hcase is a later stage, NOT claimed here. -/

namespace CollatzConjecture.ThrDDispatch2

open CollatzConjecture.ThrDDiffs
open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDSuffices
open CollatzConjecture.ThrDAssembly1
open CollatzConjecture.ThrDDmIdent

theorem dispatch2 (g d e a : ℕ) (c thr : ℝ) (had : a ≤ d)
    (hX : (1 / 2 : ℝ) ^ a < 1) (hY : (1 / 2 : ℝ) ^ g < 1)
    (hdenA : 0 < 2 * ((3 / 2 : ℝ) ^ e * (3 / 2) ^ d)
      - (3 / 2) ^ e * (3 / 2) ^ d * (1 / 2) ^ g - (3 / 2) ^ e)
    (hdenM : 0 < 2 * ((3 / 2 : ℝ) ^ e * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
      - (3 / 2) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a))
    (hdenL : 0 < 2 * (3 / 2 : ℝ) ^ e * (1 / 2) ^ a * (3 / 2) ^ d
      - (3 / 2) ^ e * (1 / 2) ^ a - 1)
    (hthr : thr ≤ c)
    (hcase : min ((2 * ((3 / 2 : ℝ) ^ e * (3 / 2) ^ d * (1 / 2) ^ g)
          + 2 * (3 / 2) ^ e - 4)
        / (2 * ((3 / 2) ^ e * (3 / 2) ^ d)
          - (3 / 2) ^ e * (3 / 2) ^ d * (1 / 2) ^ g - (3 / 2) ^ e))
        ((2 * (3 / 2 : ℝ) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a) - 4 * (1 - (1 / 2) ^ a))
          / (2 * ((3 / 2) ^ e * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
            - (3 / 2) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)))
        ≤ thr
      ∨ (2 - 4 * (1 / 2 : ℝ) ^ a + 2 * (3 / 2) ^ e * (1 / 2) ^ a)
          / (2 * (3 / 2) ^ e * (1 / 2) ^ a * (3 / 2) ^ d
            - (3 / 2) ^ e * (1 / 2) ^ a - 1)
        ≥ min ((2 * ((3 / 2 : ℝ) ^ e * (3 / 2) ^ d * (1 / 2) ^ g)
              + 2 * (3 / 2) ^ e - 4)
            / (2 * ((3 / 2) ^ e * (3 / 2) ^ d)
              - (3 / 2) ^ e * (3 / 2) ^ d * (1 / 2) ^ g - (3 / 2) ^ e))
            ((2 * (3 / 2 : ℝ) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)
                - 4 * (1 - (1 / 2) ^ a))
              / (2 * ((3 / 2) ^ e * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
                - (3 / 2) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)))) :
    betaA a (betaE e (betaD d c (betaC g c 0)))
        ≤ betaE e (betaD d c (betaC g c (betaA a 0)))
      ∨ betaA a (betaE e (betaD d c (betaC g c 0)))
        ≤ betaC g c (betaA a (betaE e (betaD d c 0)))
      ∨ betaA a (betaE e (betaD d c (betaC g c 0)))
        ≤ betaE (e + a) (betaD (d - a) c (betaC (g + a) c (betaA 0 0))) := by
  rcases some_diff_nonneg rfl hX hY hdenA hdenM hdenL hthr hcase with
    h | h | h
  · exact Or.inl (acde_ge_cdea_of_DA_nonneg g d e a c h)
  · exact Or.inr (Or.inl (deac_ge_cdea_of_DD_nonneg g d e a c h))
  · exact Or.inr (Or.inr (acde_mr_ge_cdea_of_DM_nonneg g d e a c had h))

end CollatzConjecture.ThrDDispatch2
