import Mathlib
import Collatz.Community.Ledger.FloorEscape
import Collatz.Community.Ledger.BridgeCorollaries
import Collatz.Community.Ledger.UniformFloorIteration

/-!
# Packaging: restricted `Lambda_2` floor gives `rho ≤ 1 - c`
(lean-d lane; `lean-e4a68767367f`, notes `n-b1597ad857`,
`n-841d9feb77`)

The Track-B/hedge transfer named in `n-b1597ad857` was landed
only modulo packaging: a floor `c` on the restricted
(`m i ≤ 6`) part of a nonnegative per-key decomposition of
`Lambda_2`, together with the landed telescoping bound
`rho ≤ 1 - Lambda_2`, should give the iterable contraction
`rho ≤ 1 - c`.  This file chains the landed lemmas only:

* `restricted_lambda2_floor_rho`: finite key set, `f i ≥ 0`,
  `Lambda2 = ∑ i ∈ nodes, f i` (explicit hypothesis),
  `c ≤ ∑ i ∈ nodes.filter (fun i => m i ≤ 6), f i`, and
  `rho ≤ 1 - Lambda2` (explicit hypothesis, the form supplied
  by `Lambda2Telescoping`/`BridgeCorollaries`) imply
  `rho ≤ 1 - c`, via landed
  `F34FloorIdentities.floor_of_restricted_floor`
  (`FloorEscape.lean`).
* `restricted_lambda2_floor_rho_seq`: the sequence form, a
  restricted floor at every restart `n` gives `rho n ≤ 1 - c`
  for all `n`.
* `sum_leaves_le_one_sub_of_restricted_floor`: the tree
  instantiation, importing landed
  `Lambda2Rho.sum_leaves_le_one_sub_delta`
  (`BridgeCorollaries.lean`): a restricted floor
  `c ≤ LambdaPlus + ∑ i ∈ A.filter (fun i => m i ≤ 6), s i`
  with `s ≥ 0` on `A` already gives total leaf weight
  `≤ 1 - c` when `U root ≤ 1`, so the `rho ≤ 1 - Lambda_2`
  hypothesis above is discharged in the tree model.
* `tendsto_zero_of_restricted_lambda2_floor` and
  `le_pow_mul_of_restricted_lambda2_floor`: feeding the
  sequence form into landed `UniformFloorIteration`: if
  `U (n+1) ≤ rho n * U n`, `U ≥ 0`, `0 < c < 1`, and every
  restart has the restricted floor, then
  `U n ≤ (1 - c) ^ n * U 0` and `U → 0`.

Sigma realizability, `B*` normalization, the per-key
decomposition of the concrete `Lambda_2`, and the existence
of any uniform `c > 0` over restarts all remain explicit
hypotheses; no census value is asserted.  No `S` cover /
`StepOnS` / pointwise `Q(B)` / callbacks / ChartAsk claim.
Named consumer: coordinator Track-B/hedge choice
`n-841d9feb77`, `think-caba85802515` answer `n-b1597ad857`.
-/

namespace CollatzConjecture.RestrictedLambda2Floor

open Filter Topology
open CollatzConjecture.F34FloorIdentities
open CollatzConjecture.Lambda2Telescoping
open CollatzConjecture.Lambda2Rho
open CollatzConjecture.UniformFloorIteration

variable {ι : Type*} [DecidableEq ι]

/-- Restricted `Lambda_2` floor packaging: a floor `c` on the
`m i ≤ 6` part of a nonnegative decomposition of `Lambda2`,
plus `rho ≤ 1 - Lambda2`, gives `rho ≤ 1 - c`. -/
theorem restricted_lambda2_floor_rho {nodes : Finset ι}
    {f : ι → ℝ} {m : ι → ℕ} {Lambda2 rho c : ℝ}
    (hf : ∀ i ∈ nodes, 0 ≤ f i)
    (hLambda : Lambda2 = ∑ i ∈ nodes, f i)
    (hrestricted :
      c ≤ ∑ i ∈ nodes.filter (fun i => m i ≤ 6), f i)
    (hrho : rho ≤ 1 - Lambda2) :
    rho ≤ 1 - c := by
  have hfloor : c ≤ ∑ i ∈ nodes, f i :=
    floor_of_restricted_floor hf hrestricted
  linarith

/-- Sequence form: a restricted floor at every restart gives
`rho n ≤ 1 - c` for all `n`, the input shape of
`UniformFloorIteration`. -/
theorem restricted_lambda2_floor_rho_seq
    {nodes : ℕ → Finset ι} {f : ℕ → ι → ℝ} {m : ℕ → ι → ℕ}
    {Lambda2 rho : ℕ → ℝ} {c : ℝ}
    (hf : ∀ n, ∀ i ∈ nodes n, 0 ≤ f n i)
    (hLambda : ∀ n, Lambda2 n = ∑ i ∈ nodes n, f n i)
    (hrestricted : ∀ n,
      c ≤ ∑ i ∈ (nodes n).filter (fun i => m n i ≤ 6), f n i)
    (hrho : ∀ n, rho n ≤ 1 - Lambda2 n) :
    ∀ n, rho n ≤ 1 - c :=
  fun n => restricted_lambda2_floor_rho (hf n) (hLambda n)
    (hrestricted n) (hrho n)

/-- Tree instantiation: in the landed `Lambda2Telescoping`
tree model, a restricted floor on the `A`-sum already gives
total leaf weight `≤ 1 - c`.  Here `LambdaPlus + ∑ i ∈ A, s i`
plays the role of `Lambda_2` and `∑ i ∈ leaves, U i` the role
of `rho`, discharging the `rho ≤ 1 - Lambda_2` hypothesis of
`restricted_lambda2_floor_rho` via landed
`sum_leaves_le_one_sub_delta`. -/
theorem sum_leaves_le_one_sub_of_restricted_floor
    {internal leaves A B : Finset ι} {root : ι}
    {U s : ι → ℝ} {children : ι → Finset ι} {m : ι → ℕ}
    {LambdaPlus c : ℝ}
    (hdisj : Disjoint internal leaves)
    (hroot : root ∈ internal ∪ leaves)
    (hpair : (internal : Set ι).PairwiseDisjoint children)
    (hunion : internal.biUnion children
      = (internal ∪ leaves) \ {root})
    (hA : A ⊆ internal) (hB : B ⊆ internal)
    (hAB : Disjoint A B)
    (hs0 : ∀ i ∈ A, 0 ≤ s i)
    (hs : ∀ i ∈ A, s i ≤ localLoss U children i)
    (hLambda : LambdaPlus ≤ ∑ i ∈ B, localLoss U children i)
    (hL : ∀ i ∈ internal, 0 ≤ localLoss U children i)
    (hrestricted :
      c ≤ LambdaPlus + ∑ i ∈ A.filter (fun i => m i ≤ 6), s i)
    (hrootU : U root ≤ 1) :
    ∑ i ∈ leaves, U i ≤ 1 - c := by
  have hsum : ∑ i ∈ A.filter (fun i => m i ≤ 6), s i
      ≤ ∑ i ∈ A, s i :=
    restricted_sum_le_total hs0
  exact sum_leaves_le_one_sub_delta hdisj hroot hpair hunion
    hA hB hAB hs0 hs hLambda hL (by linarith) hrootU

/-- Geometric form: restricted floors at every restart, with
`U (n+1) ≤ rho n * U n` and `U ≥ 0`, iterate to
`U n ≤ (1 - c) ^ n * U 0` (landed `UniformFloorIteration`). -/
theorem le_pow_mul_of_restricted_lambda2_floor
    {nodes : ℕ → Finset ι} {f : ℕ → ι → ℝ} {m : ℕ → ι → ℕ}
    {Lambda2 rho U : ℕ → ℝ} {c : ℝ}
    (hc : c ≤ 1)
    (hU : ∀ n, 0 ≤ U n)
    (hstep : ∀ n, U (n + 1) ≤ rho n * U n)
    (hf : ∀ n, ∀ i ∈ nodes n, 0 ≤ f n i)
    (hLambda : ∀ n, Lambda2 n = ∑ i ∈ nodes n, f n i)
    (hrestricted : ∀ n,
      c ≤ ∑ i ∈ (nodes n).filter (fun i => m n i ≤ 6), f n i)
    (hrho : ∀ n, rho n ≤ 1 - Lambda2 n) (n : ℕ) :
    U n ≤ (1 - c) ^ n * U 0 := by
  have hrho' : ∀ k, rho k ≤ 1 - c :=
    restricted_lambda2_floor_rho_seq hf hLambda hrestricted hrho
  refine le_pow_mul_of_step_le hc (fun k => ?_) n
  exact le_trans (hstep k)
    (mul_le_mul_of_nonneg_right (hrho' k) (hU k))

/-- Limit form: with `0 < c < 1` the alive weight tends to
`0`.  The uniform restricted floor is an explicit hypothesis,
not proved here. -/
theorem tendsto_zero_of_restricted_lambda2_floor
    {nodes : ℕ → Finset ι} {f : ℕ → ι → ℝ} {m : ℕ → ι → ℕ}
    {Lambda2 rho U : ℕ → ℝ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    (hU : ∀ n, 0 ≤ U n)
    (hstep : ∀ n, U (n + 1) ≤ rho n * U n)
    (hf : ∀ n, ∀ i ∈ nodes n, 0 ≤ f n i)
    (hLambda : ∀ n, Lambda2 n = ∑ i ∈ nodes n, f n i)
    (hrestricted : ∀ n,
      c ≤ ∑ i ∈ (nodes n).filter (fun i => m n i ≤ 6), f n i)
    (hrho : ∀ n, rho n ≤ 1 - Lambda2 n) :
    Tendsto U atTop (𝓝 0) := by
  have hrho' : ∀ k, rho k ≤ 1 - c :=
    restricted_lambda2_floor_rho_seq hf hLambda hrestricted hrho
  refine tendsto_zero_of_step_le hc0 hc1 hU (fun k => ?_)
  exact le_trans (hstep k)
    (mul_le_mul_of_nonneg_right (hrho' k) (hU k))

end CollatzConjecture.RestrictedLambda2Floor
