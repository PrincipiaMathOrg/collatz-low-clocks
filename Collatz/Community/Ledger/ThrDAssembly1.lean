import Mathlib
import Collatz.Community.Ledger.ThrDDiffs
import Collatz.Community.Ledger.ThrDBetaBlocks
import Collatz.Community.Ledger.ThrDBetaDiffs
import Collatz.Community.Ledger.ThrDIdent
import Collatz.Community.Ledger.ThrDParams

/-! [lean-c] Stage 16 draft for lean-18a4a177c455: assembly glue.
Partner-sign criteria in beta coordinates: D_A ≥ 0 gives
ACDE(s) ≥ CDEA(s), D_D ≥ 0 gives DEAC(s) ≥ CDEA(s), and the
weighted-identity case X*U*V*Y ≤ 1 (paper: X*z ≤ 1) yields one of
the two partners, for a ≥ 1, g ≥ 1, c ≥ -2.  Case dispatch
(delta>D / non-special / (3,1) / (2,1)) and thr_D identification
are later stages, NOT claimed here. -/

namespace CollatzConjecture.ThrDAssembly1

open CollatzConjecture.ThrDDiffs
open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDIdent
open CollatzConjecture.ThrDParams

theorem acde_ge_cdea_of_DA_nonneg (g d e a : ℕ) (c : ℝ)
    (h : 0 ≤ DA ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ g) ((3 / 2 : ℝ) ^ e)
          ((3 / 2 : ℝ) ^ e * (3 / 2 : ℝ) ^ d) c) :
    betaA a (betaE e (betaD d c (betaC g c 0)))
      ≤ betaE e (betaD d c (betaC g c (betaA a 0))) := by
  have hid := acde_eq_DA g d e a c
  linarith [hid, h]

theorem deac_ge_cdea_of_DD_nonneg (g d e a : ℕ) (c : ℝ)
    (h : 0 ≤ DD ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ g) ((3 / 2 : ℝ) ^ e)
          ((3 / 2 : ℝ) ^ d) c) :
    betaA a (betaE e (betaD d c (betaC g c 0)))
      ≤ betaC g c (betaA a (betaE e (betaD d c 0))) := by
  have hid := deac_eq_DD g d e a c
  linarith [hid, h]

/-- Weighted case: X*U*V*Y ≤ 1 implies ACDE(s) ≥ CDEA(s) or
DEAC(s) ≥ CDEA(s). -/
theorem partner_ge_cdea_of_prod_le_one (g d e a : ℕ) (c : ℝ)
    (ha : 1 ≤ a) (hg : 1 ≤ g) (hc : -2 ≤ c)
    (hprod : (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ e * (1 / 2) ^ g ≤ 1) :
    betaA a (betaE e (betaD d c (betaC g c 0)))
        ≤ betaE e (betaD d c (betaC g c (betaA a 0)))
      ∨ betaA a (betaE e (betaD d c (betaC g c 0)))
        ≤ betaC g c (betaA a (betaE e (betaD d c 0))) := by
  have hX0 : (0 : ℝ) < (1 / 2) ^ a := half_pow_pos a
  have hX1 : (1 / 2 : ℝ) ^ a < 1 := half_pow_lt_one ha
  have hY0 : (0 : ℝ) < (1 / 2) ^ g := half_pow_pos g
  have hY1 : (1 / 2 : ℝ) ^ g < 1 := half_pow_lt_one hg
  have hW : (3 / 2 : ℝ) ^ e * (3 / 2) ^ d = (3 / 2) ^ e * (3 / 2) ^ d := rfl
  rcases @max_DA_DD_nonneg _ _ _ _ _ c hW hX0 hX1 hY0 hY1 (by linarith) hprod with h | h
  · exact Or.inl (acde_ge_cdea_of_DA_nonneg g d e a c h)
  · exact Or.inr (deac_ge_cdea_of_DD_nonneg g d e a c h)

end CollatzConjecture.ThrDAssembly1
