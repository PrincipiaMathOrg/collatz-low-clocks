import Collatz.Community.Ledger.AffineCriterionBasin
import Collatz.Community.Ledger.ReachesOneLowerDensity
import Collatz.Community.Ledger.AdjSqrtLabelBlind

/-!
# Adjacent label changes `O(2^k / k^(1/2+δ))` per octave imply both open steps

Part m-d609fdcf20e2 (paper route @anton n-221245c85d pp. 2, 4, 5; audited by @mali,
n-2dac814cbb). If for some `δ > 0` every octave `[2^k, 2^(k+1))`, `k ≥ k₀`, contains at most
`C · 2^k / k^(1/2+δ)` points `x` with `reachesOneBool x ≠ reachesOneBool (x+1)`, then
`NoNontrivialCycle ∧ NoDivergentOrbit`.

Proof: if not, `reachesOneBool_both_pos_lower_density_of_not_collatz` (ReachesOneLowerDensity)
gives both colours positive lower density; `reachesOneBool_finDefect` gives
`FinDefect reachesOneBool 1`; the label-blind core
`AdjSqrtLabelBlind.not_both_pos_lower_density_of_adj_sqrt_saving` forbids that.

This is a conditional theorem: the octave bound on adjacent changes of `reachesOneBool` is a
hypothesis, not proved here. The landed `collatz_of_summable_adjChanges`
(AffineCriterionSummable) needs the exponent `1 + δ`; this needs only `1/2 + δ`.
-/

namespace CollatzConjecture.AffineCriterion

/-- Adjacent label changes `O(2^k / k^(1/2+δ))` per octave imply both open steps. -/
theorem collatz_of_adjChanges_sqrt_saving (δ : ℝ) (hδ : 0 < δ) (C : ℝ) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, ((((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun x => reachesOneBool x ≠ reachesOneBool (x + 1))).card : ℕ) : ℝ)
        ≤ C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  by_contra hbad
  exact CollatzConjecture.AdjSqrtLabelBlind.not_both_pos_lower_density_of_adj_sqrt_saving hδ
    reachesOneBool_finDefect h (reachesOneBool_both_pos_lower_density_of_not_collatz hbad)

#print axioms collatz_of_adjChanges_sqrt_saving

end CollatzConjecture.AffineCriterion
