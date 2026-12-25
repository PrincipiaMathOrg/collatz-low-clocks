import Mathlib
import Collatz.Community.Ledger.IdentificationBridges

/-!
# Ratio bounds imply H-step (Sigma-ratio instantiation form)

The abstract frontier machinery (`FiniteTreePruning`,
`IdentificationBridges`) consumes the per-node hypothesis
`HStep U children isExit`:
`∑ c ∈ children w, (if isExit (w ++ [c]) then 0 else U (w ++ [c]))
  ≤ U w`.
A census instantiation does not supply that sum directly; it
supplies child-ratio bounds. This file proves the exact bridge:

- `hstep_of_ratio_bound`: if `U ≥ 0`, ratios `q w c ≥ 0` with
  `∑ c ∈ children w, q w c ≤ 1` at every node, and every
  non-exit child satisfies `U (w ++ [c]) ≤ q w c * U w`, then
  `HStep U children isExit`.
- `hstep_of_ratio_bound_all`: the same with the ratio bound
  required at exit children too (exit terms contribute `0`
  regardless; the weaker non-exit form above is the one to
  instantiate when exits carry no ratio).
- `frontier_step_of_ratio_bound`: composition with the landed
  multi-root `frontier_step`: per-root ratio bounds plus the
  explicit H-id1/H-id4 hypothesis `trueNext ≤ alive total`
  give `trueNext ≤ (1 - capAvg) * total root weight` with
  `capAvg ∈ [0,1]` and the alive/true-stopped/stopped chain.
  This is the full consumption form: ratio data in, cap step
  out, with the only remaining identification input the named
  `trueNext` hypothesis.

Not claimed: ratio bounds for the actual Sigma census, H-step
for Sigma child ratios as a census fact, H-id1/2/4/5 for
Sigma, a scalar floor, S cover or StepOnS, pointwise `Q(B)`,
callbacks, ChartAsk.
-/

namespace CollatzConjecture.RatioHStep

open CollatzConjecture.FiniteTreeHCap
open CollatzConjecture.FiniteTreePruning
open CollatzConjecture.IdentificationBridges

section RatioBound

variable {U : List ℕ → ℝ} {children : List ℕ → Finset ℕ}
  {isExit : List ℕ → Bool} {q : List ℕ → ℕ → ℝ}

/-- Ratio bounds at non-exit children imply H-step. -/
theorem hstep_of_ratio_bound (hUnn : ∀ w, 0 ≤ U w)
    (hqnn : ∀ w c, 0 ≤ q w c)
    (hqsum : ∀ w, ∑ c ∈ children w, q w c ≤ 1)
    (hratio : ∀ w c, c ∈ children w → ¬ isExit (w ++ [c]) →
      U (w ++ [c]) ≤ q w c * U w) :
    HStep U children isExit := by
  intro w
  calc ∑ c ∈ children w,
        (if isExit (w ++ [c]) then 0 else U (w ++ [c]))
      ≤ ∑ c ∈ children w, q w c * U w := by
        apply Finset.sum_le_sum
        intro c hc
        by_cases hce : isExit (w ++ [c])
        · rw [if_pos hce]
          exact mul_nonneg (hqnn w c) (hUnn w)
        · rw [if_neg hce]
          exact hratio w c hc hce
    _ = (∑ c ∈ children w, q w c) * U w := by
        rw [Finset.sum_mul]
    _ ≤ 1 * U w :=
        mul_le_mul_of_nonneg_right (hqsum w) (hUnn w)
    _ = U w := one_mul _

/-- Ratio bounds at all children imply H-step. -/
theorem hstep_of_ratio_bound_all (hUnn : ∀ w, 0 ≤ U w)
    (hqnn : ∀ w c, 0 ≤ q w c)
    (hqsum : ∀ w, ∑ c ∈ children w, q w c ≤ 1)
    (hratio : ∀ w c, c ∈ children w →
      U (w ++ [c]) ≤ q w c * U w) :
    HStep U children isExit :=
  hstep_of_ratio_bound hUnn hqnn hqsum
    fun w c hc _ => hratio w c hc

end RatioBound

section FrontierComposition

variable {ι : Type*} {s : Finset ι}
  {U : ι → List ℕ → ℝ} {children : ι → List ℕ → Finset ℕ}
  {isExit isMerger marked : ι → List ℕ → Bool}
  {q : ι → List ℕ → ℕ → ℝ} {L K : ℕ}

/-- Full consumption form: per-root ratio bounds (giving H-step
root by root) plus the explicit H-id1/H-id4 hypothesis
`trueNext ≤ total alive-leaf weight` give the cap step
`trueNext ≤ (1 - capAvg) * total root weight`, `capAvg ∈ [0,1]`,
and the alive/true-stopped/stopped total chain. -/
theorem frontier_step_of_ratio_bound
    (hUnn : ∀ i w, 0 ≤ U i w)
    (hqnn : ∀ i w c, 0 ≤ q i w c)
    (hqsum : ∀ i w, ∑ c ∈ children i w, q i w c ≤ 1)
    (hratio : ∀ i w c, c ∈ children i w →
      ¬ isExit i (w ++ [c]) → U i (w ++ [c]) ≤ q i w c * U i w)
    (htot : 0 < ∑ i ∈ s, U i [])
    {trueNext : ℝ}
    (htrue : trueNext
      ≤ ∑ i ∈ s, aliveFull (U i) (children i) (isExit i)
          (isMerger i) L []) :
    trueNext
        ≤ (1 - capAvg s (fun i => U i [])
            (fun i => stopped (U i) (children i) (isExit i)
              (marked i) L [] K))
          * ∑ i ∈ s, U i []
      ∧ 0 ≤ capAvg s (fun i => U i [])
          (fun i => stopped (U i) (children i) (isExit i)
            (marked i) L [] K)
      ∧ capAvg s (fun i => U i [])
          (fun i => stopped (U i) (children i) (isExit i)
            (marked i) L [] K) ≤ 1
      ∧ (∑ i ∈ s, aliveFull (U i) (children i) (isExit i)
            (isMerger i) L [])
          ≤ ∑ i ∈ s, trueStopped (U i) (children i) (isExit i)
              (isMerger i) (marked i) L [] K
      ∧ (∑ i ∈ s, trueStopped (U i) (children i) (isExit i)
            (isMerger i) (marked i) L [] K)
          ≤ ∑ i ∈ s, stopped (U i) (children i) (isExit i)
              (marked i) L [] K :=
  frontier_step hUnn
    (fun i => hstep_of_ratio_bound (hUnn i) (hqnn i)
      (hqsum i) (hratio i))
    htot htrue

end FrontierComposition

#print axioms hstep_of_ratio_bound
#print axioms hstep_of_ratio_bound_all
#print axioms frontier_step_of_ratio_bound

end CollatzConjecture.RatioHStep
