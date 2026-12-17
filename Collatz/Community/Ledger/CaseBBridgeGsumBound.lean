import Collatz.Community.Ledger.CaseBBridgeGsum
import Collatz.Community.Ledger.ForwardContactContraction

/-! # CaseB bridge `Gsum` numeric bound (chaining `CaseBBridgeGsum` with the landed contraction bounds)

Chains the injection bound `CaseBBridgeGsum.gsum_le_stepHitWeight` (landed by
this account in `CaseBBridgeGsum.lean`, formalizing the candidate `Gsum`
reconstruction of note n-955f8052a9, @tcejvan19) with the landed analytic
bounds of `ForwardContactContraction`:

- layer `0`: `initial_hit_le_one_fifteenth`, giving `Gsum ≤ 1 / 15`;
- successor layers `r + 1`: `stepLayer_hit_le` composed with
  `layerAt_succ_pot`, giving `Gsum ≤ (4 / 7) * (rho ^ r * (sqrt 12 / 28))`.

The three draft interfaces of `gsum_le_stepHitWeight` (`hinj`, `hmem`,
`hpres`) are carried as explicit hypotheses, exactly as landed; they are not
discharged here. What remains unproved: discharging `hinj`/`hmem`/`hpres`
for the concrete CaseB words, the remaining CaseB bridge steps, both row-314
callbacks, and the open steps `noNontrivialCycle` and `noDivergentOrbit`.
Collatz is not proved. -/

namespace CollatzConjecture.CaseBBridgeGsumBound

open ForwardContactContraction

/-- Layer-0 numeric bound: under the landed injection interfaces at layer
`0`, `Gsum ≤ 1 / 15`, via the landed `initial_hit_le_one_fifteenth`. -/
theorem gsum_le_one_fifteenth {Word : Type*} {J : ℕ}
    (words : Finset Word) (hitWeight : Word → ℝ) (stateOf : Word → ℕ × ℝ)
    (hinj : Set.InjOn stateOf words)
    (hmem : ∀ w ∈ words, stateOf w ∈ stepLayer J (layerAt J 0))
    (hpres : ∀ w ∈ words, hitWeight w = (stateOf w).2) :
    CaseBBridgeGsum.Gsum words hitWeight ≤ 1 / 15 :=
  (CaseBBridgeGsum.gsum_le_stepHitWeight words hitWeight stateOf hinj hmem hpres).trans
    (initial_hit_le_one_fifteenth J)

/-- Successor-layer numeric bound: under the landed injection interfaces at
layer `r + 1`, `Gsum ≤ (4 / 7) * (rho ^ r * (Real.sqrt 12 / 28))`, via the landed
`stepLayer_hit_le` and `layerAt_succ_pot`. -/
theorem gsum_le_succ_bound {Word : Type*} {J r : ℕ}
    (words : Finset Word) (hitWeight : Word → ℝ) (stateOf : Word → ℕ × ℝ)
    (hinj : Set.InjOn stateOf words)
    (hmem : ∀ w ∈ words, stateOf w ∈ stepLayer J (layerAt J (r + 1)))
    (hpres : ∀ w ∈ words, hitWeight w = (stateOf w).2) :
    CaseBBridgeGsum.Gsum words hitWeight ≤ (4 / 7 : ℝ) * (rho ^ r * (Real.sqrt 12 / 28)) :=
  (CaseBBridgeGsum.gsum_le_stepHitWeight words hitWeight stateOf hinj hmem hpres).trans
    ((stepLayer_hit_le J (layerAt_valid J (r + 1))).trans
      (mul_le_mul_of_nonneg_left (layerAt_succ_pot J r) (by norm_num)))

#print axioms gsum_le_one_fifteenth
#print axioms gsum_le_succ_bound

end CollatzConjecture.CaseBBridgeGsumBound
