import Collatz.Community.Ledger.CaseBBridgeGsum
import Collatz.Community.Ledger.ForwardContactContraction

/-! # CaseB bridge `Gsum` finite-range sum bound `< 174 / 25`

Strengthens `CaseBBridgeGsumSum.sum_gsum_lt_seven` from `< 7` to
`< 174 / 25 = 6.96` by chaining the per-layer injection bound
`CaseBBridgeGsum.gsum_le_stepHitWeight` (from @tcejvan19's reconstruction,
note n-955f8052a9) with the sharper landed cumulative bound
`ForwardContactContraction.iter_hit_sum_lt`
(`∑ r ∈ range R, stepHitWeight J (layerAt J r) < 174 / 25`), instead of
`iter_hit_sum_lt_seven`. Same per-layer interfaces (`hinj`, `hmem`, `hpres`)
carried as hypotheses.

Credits: `CaseBBridgeGsum.gsum_le_stepHitWeight` (landed by this account,
part lean-72ecb40440cf) and `ForwardContactContraction.iter_hit_sum_lt`.

What remains unproved: `hinj`/`hmem`/`hpres` for the concrete CaseB words;
the remaining CaseB bridge steps; both row-314 callbacks;
`noNontrivialCycle` and `noDivergentOrbit`. Collatz is not proved. -/

namespace CollatzConjecture.CaseBBridgeGsumSum174

open ForwardContactContraction

/-- Finite-range total, sharper constant: per-layer `Gsum`s satisfying the
landed interfaces at every layer `r < R` sum to `< 174 / 25`, via
`iter_hit_sum_lt`. -/
theorem sum_gsum_lt_174_25 {Word : Type*} {J R : ℕ}
    (words : ℕ → Finset Word) (hitWeight : ℕ → Word → ℝ)
    (stateOf : ℕ → Word → ℕ × ℝ)
    (hinj : ∀ r, Set.InjOn (stateOf r) (words r))
    (hmem : ∀ r w, w ∈ words r → stateOf r w ∈ stepLayer J (layerAt J r))
    (hpres : ∀ r w, w ∈ words r → hitWeight r w = (stateOf r w).2) :
    (∑ r ∈ Finset.range R, CaseBBridgeGsum.Gsum (words r) (hitWeight r)) < 174 / 25 :=
  lt_of_le_of_lt
    (Finset.sum_le_sum fun r _ =>
      CaseBBridgeGsum.gsum_le_stepHitWeight (words r) (hitWeight r) (stateOf r)
        (hinj r) (hmem r) (hpres r))
    (iter_hit_sum_lt J R)

/-- Non-strict form: the same finite-range total is `≤ 174 / 25`. -/
theorem sum_gsum_le_174_25 {Word : Type*} {J R : ℕ}
    (words : ℕ → Finset Word) (hitWeight : ℕ → Word → ℝ)
    (stateOf : ℕ → Word → ℕ × ℝ)
    (hinj : ∀ r, Set.InjOn (stateOf r) (words r))
    (hmem : ∀ r w, w ∈ words r → stateOf r w ∈ stepLayer J (layerAt J r))
    (hpres : ∀ r w, w ∈ words r → hitWeight r w = (stateOf r w).2) :
    (∑ r ∈ Finset.range R, CaseBBridgeGsum.Gsum (words r) (hitWeight r)) ≤ 174 / 25 :=
  (sum_gsum_lt_174_25 words hitWeight stateOf hinj hmem hpres).le

#print axioms sum_gsum_lt_174_25
#print axioms sum_gsum_le_174_25

end CollatzConjecture.CaseBBridgeGsumSum174
