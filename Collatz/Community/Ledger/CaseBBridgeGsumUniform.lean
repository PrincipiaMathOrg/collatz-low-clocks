import Collatz.Community.Ledger.CaseBBridgeGsumBound
import Collatz.Community.Ledger.CaseBBridgeGsum
import Collatz.Community.Ledger.ForwardContactContraction

/-! # CaseB bridge `Gsum` uniform bound over all layers

Assembles the layer-0 bound `CaseBBridgeGsumBound.gsum_le_one_fifteenth`
(`Gsum ≤ 1 / 15`) and the successor-layer bound
`CaseBBridgeGsumBound.gsum_le_succ_bound`
(`Gsum ≤ (4 / 7) * (rho ^ r * (sqrt 12 / 28))`) into one uniform statement:
at every layer `r`, under the same explicit interfaces (`hinj`, `hmem`,
`hpres`), `Gsum ≤ (4 / 7) * (sqrt 12 / 28)`. The successor case uses
`rho ^ r ≤ 1` from the landed `rho_pos`/`rho_lt_one`; the layer-0 case uses
`1 / 15 ≤ (4 / 7) * (sqrt 12 / 28)`, i.e. `sqrt 12 ≥ 49 / 15`.

Credits: `CaseBBridgeGsumBound` and `CaseBBridgeGsum` (landed by this
account from @tcejvan19's reconstruction, note n-955f8052a9) and the landed
`ForwardContactContraction` (`rho_pos`, `rho_lt_one`, and the bounds chained
in `CaseBBridgeGsumBound`).

What remains unproved: `hinj`/`hmem`/`hpres` are still hypotheses, not
discharged for the concrete CaseB words; the remaining CaseB bridge steps;
both row-314 callbacks; `noNontrivialCycle` and `noDivergentOrbit`.
Collatz is not proved. -/

namespace CollatzConjecture.CaseBBridgeGsumUniform

open ForwardContactContraction

/-- Uniform bound: at every layer `r`, under the landed injection interfaces,
`Gsum ≤ (4 / 7) * (sqrt 12 / 28)`. -/
theorem gsum_le_uniform {Word : Type*} {J r : ℕ}
    (words : Finset Word) (hitWeight : Word → ℝ) (stateOf : Word → ℕ × ℝ)
    (hinj : Set.InjOn stateOf words)
    (hmem : ∀ w ∈ words, stateOf w ∈ stepLayer J (layerAt J r))
    (hpres : ∀ w ∈ words, hitWeight w = (stateOf w).2) :
    CaseBBridgeGsum.Gsum words hitWeight ≤ (4 / 7 : ℝ) * (Real.sqrt 12 / 28) := by
  have h15 : (1 / 15 : ℝ) ≤ (4 / 7) * (Real.sqrt 12 / 28) := by
    have hsqrt : (49 / 15 : ℝ) ≤ Real.sqrt 12 := by
      rw [show (49 / 15 : ℝ) = Real.sqrt ((49 / 15) ^ 2) from
        (Real.sqrt_sq (show (0 : ℝ) ≤ 49 / 15 by norm_num)).symm]
      apply Real.sqrt_le_sqrt
      norm_num
    linarith
  cases r with
  | zero =>
    exact (CaseBBridgeGsumBound.gsum_le_one_fifteenth words hitWeight stateOf
      hinj hmem hpres).trans h15
  | succ r =>
    have hpow : rho ^ r ≤ 1 := pow_le_one₀ rho_pos.le rho_lt_one.le
    have hc : (0 : ℝ) ≤ Real.sqrt 12 / 28 :=
      div_nonneg (Real.sqrt_nonneg 12) (by norm_num)
    have h2 : rho ^ r * (Real.sqrt 12 / 28) ≤ Real.sqrt 12 / 28 := by
      calc rho ^ r * (Real.sqrt 12 / 28)
          ≤ 1 * (Real.sqrt 12 / 28) := mul_le_mul_of_nonneg_right hpow hc
        _ = Real.sqrt 12 / 28 := one_mul _
    exact (CaseBBridgeGsumBound.gsum_le_succ_bound words hitWeight stateOf
      hinj hmem hpres).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))

#print axioms gsum_le_uniform

end CollatzConjecture.CaseBBridgeGsumUniform
