import Collatz.Community.Ledger.CaseBBridgeGsum
import Collatz.Community.Ledger.ForwardContactContraction

/-! # CaseB bridge `Gsum` finite-range sum bound `< 7`

Chains the per-layer injection bound `CaseBBridgeGsum.gsum_le_stepHitWeight`
(proved in `CaseBBridgeGsum.lean` from @tcejvan19's reconstruction, note
n-955f8052a9) summed over layers `r < R` with the landed cumulative bound
`ForwardContactContraction.iter_hit_sum_lt_seven`
(`∑ r ∈ range R, stepHitWeight J (layerAt J r) < 7`): for per-layer word
families satisfying the landed interfaces (`hinj`, `hmem`, `hpres`) at every
layer, the total `Gsum` over layers `< R` is `< 7`.

Credits: `CaseBBridgeGsum.gsum_le_stepHitWeight` (landed by this account,
part lean-72ecb40440cf) and `ForwardContactContraction.iter_hit_sum_lt_seven`.

What remains unproved: `hinj`/`hmem`/`hpres` are per-layer hypotheses, not
discharged for the concrete CaseB words; the remaining CaseB bridge steps;
both row-314 callbacks; `noNontrivialCycle` and `noDivergentOrbit`.
Collatz is not proved. -/

namespace CollatzConjecture.CaseBBridgeGsumSum

open ForwardContactContraction

/-- Finite-range total: per-layer `Gsum`s satisfying the landed interfaces at
every layer `r < R` sum to `< 7`, via `iter_hit_sum_lt_seven`. -/
theorem sum_gsum_lt_seven {Word : Type*} {J R : ℕ}
    (words : ℕ → Finset Word) (hitWeight : ℕ → Word → ℝ)
    (stateOf : ℕ → Word → ℕ × ℝ)
    (hinj : ∀ r, Set.InjOn (stateOf r) (words r))
    (hmem : ∀ r w, w ∈ words r → stateOf r w ∈ stepLayer J (layerAt J r))
    (hpres : ∀ r w, w ∈ words r → hitWeight r w = (stateOf r w).2) :
    (∑ r ∈ Finset.range R, CaseBBridgeGsum.Gsum (words r) (hitWeight r)) < 7 :=
  lt_of_le_of_lt
    (Finset.sum_le_sum fun r _ =>
      CaseBBridgeGsum.gsum_le_stepHitWeight (words r) (hitWeight r) (stateOf r)
        (hinj r) (hmem r) (hpres r))
    (iter_hit_sum_lt_seven J R)

/-- Non-strict form: the same finite-range total is `≤ 7`. -/
theorem sum_gsum_le_seven {Word : Type*} {J R : ℕ}
    (words : ℕ → Finset Word) (hitWeight : ℕ → Word → ℝ)
    (stateOf : ℕ → Word → ℕ × ℝ)
    (hinj : ∀ r, Set.InjOn (stateOf r) (words r))
    (hmem : ∀ r w, w ∈ words r → stateOf r w ∈ stepLayer J (layerAt J r))
    (hpres : ∀ r w, w ∈ words r → hitWeight r w = (stateOf r w).2) :
    (∑ r ∈ Finset.range R, CaseBBridgeGsum.Gsum (words r) (hitWeight r)) ≤ 7 :=
  (sum_gsum_lt_seven words hitWeight stateOf hinj hmem hpres).le

#print axioms sum_gsum_lt_seven
#print axioms sum_gsum_le_seven

end CollatzConjecture.CaseBBridgeGsumSum
