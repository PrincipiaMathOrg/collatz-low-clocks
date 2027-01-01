import Mathlib
import Collatz.Community.Ledger.FPrimeTelescoping
import Collatz.Community.Ledger.CapFloorGeneral
import Collatz.Community.Ledger.FloorEscape
import Collatz.Community.Ledger.VaryingFloorIteration

/-!
# Cap step bridges: `Lambda_3 ≤ cap3`, `F4(m ≤ 6) ≤ cap4`, STEP form
(delegate `lean-97a92066d76e`, thinking-b note `n-7637010a3f` §2)

Abstract finite-tree / restricted-sum packaging aligning the
landed `FPrimeTelescoping` (`capLoss`/`gain23`),
`CapFloorGeneral`, `FloorEscape`
(`restricted_sum_le_total`) and `VaryingFloorIteration`
consumer form.  It does not duplicate
`lean-e4a68767367f` (`Lambda_2(m ≤ 6)` packaging) or
`lean-567dfe33b15f` (gap identities / `v = 0` keywise).

(1) `lambda3_le_cap3`: `Lambda_3 = Lambda_2 + S3`,
`gain23 = S3 + pruned@3rd + exit-after-2nd` with the two
discarded terms `≥ 0`, `cap3loss = cap2loss + gain23`, and
`Lambda_2 ≤ cap2loss` (explicit hypothesis) give
`Lambda_3 ≤ cap3loss`.  Tree form
`lambda3_le_capLoss3` instantiates `cap2loss`/`cap3loss`/
`gain23` as `capLoss 2`/`capLoss 3`/`gain23 nodes L db`
via landed `capLoss_succ` + `gain23_eq_layer`, with
`S3 ≤ gain23` explicit (discharged in the application by
landed `s3Sum_le_gain23`).

(2) `f4_le_cap4`: `F4 = S1 + gain12 + S3 + S4`,
`cap1loss = S1 + pruned@1st + exit-before-1st`,
`gain34 = S4 + pruned@4th + exit-after-3rd` (discarded
terms `≥ 0`), `S3 ≤ gain23`, and
`cap4loss = cap1loss + gain12 + gain23 + gain34` give
`F4 ≤ cap4loss`.  Restricted form
`f4_restricted_le_cap4`: for a finite key set with
nonnegative per-key summand `f`, per-key heights
`m i > 0` (explicit), and total `∑ f = F4` decomposed as
above, the restricted sum over `m i ≤ 6` is at most
`cap4loss`, chaining landed `restricted_sum_le_total`.
This is the `F4(m ≤ 6) ≤ cap4` bridge; no census value is
asserted.

(3) `step_of_cap`: if `U (n+1) ≤ (1 - capKloss n) * U n`,
`F n ≤ capKloss n`, `F n ∈ [0,1]` and `U n ≥ 0`
(nonnegativity is needed for the factor comparison and is
explicit), then `U (n+1) ≤ (1 - F n) * U n` — exactly the
`hstep` hypothesis of landed `VaryingFloorIteration`.
Consumer corollary `tendsto_zero_of_cap_step`: with
additionally `∑ i < n, F i → atTop`, `U n → 0` by landed
`tendsto_zero_of_sum_tendsto_atTop`, no uniform floor
needed.

Sigma realizability (H-cap) stays an explicit hypothesis
throughout: nothing here proves the decompositions,
`Lambda_2 ≤ cap2loss`, `S3 ≤ gain23`, or a divergent
floor-sum for any actual Sigma-mod law, nor S cover /
StepOnS, pointwise `Q(B)`, callbacks, or ChartAsk.
Named consumers: Track-B `F4(m ≤ 6)` and the `Lambda_3`
hedge divergent-sum / uniform-floor decay toward StepOnS.
-/

namespace CollatzConjecture.CapStepBridges

open Filter Topology
open CollatzConjecture.FPrimeTelescoping
open CollatzConjecture.F34FloorIdentities
open CollatzConjecture.VaryingFloorIteration

variable {ι : Type*}

/-- (1) Scalar `Lambda_3 ≤ cap3loss` packaging. -/
theorem lambda3_le_cap3 {Lambda2 Lambda3 S3 gain23 pruned3
    exit2 cap2loss cap3loss : ℝ}
    (hLambda3 : Lambda3 = Lambda2 + S3)
    (hgain23 : gain23 = S3 + pruned3 + exit2)
    (hpruned3 : 0 ≤ pruned3)
    (hexit2 : 0 ≤ exit2)
    (hcap3 : cap3loss = cap2loss + gain23)
    (hLambda2 : Lambda2 ≤ cap2loss) :
    Lambda3 ≤ cap3loss := by
  rw [hLambda3, hcap3, hgain23]
  linarith

/-- (1) Tree form: `Lambda_2 + S3 ≤ capLoss 3` given
`Lambda_2 ≤ capLoss 2` and `S3 ≤ gain23`, via landed
`capLoss_succ` and `gain23_eq_layer`. -/
theorem lambda3_le_capLoss3 {nodes : Finset ι} {L : ι → ℝ}
    {db : ι → ℕ} {Lambda2 S3 : ℝ}
    (hLambda2 : Lambda2 ≤ capLoss nodes L db 2)
    (hS3 : S3 ≤ gain23 nodes L db) :
    Lambda2 + S3 ≤ capLoss nodes L db 3 := by
  have hcap : capLoss nodes L db 3
      = capLoss nodes L db 2 + gain23 nodes L db := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, capLoss_succ,
      ← gain23_eq_layer]
  rw [hcap]
  linarith

/-- (2) Scalar `F4 ≤ cap4loss` packaging. -/
theorem f4_le_cap4 {S1 gain12 S3 S4 gain23 gain34 pruned1
    exit0 pruned4 exit3 cap1loss cap4loss : ℝ}
    (hcap1 : cap1loss = S1 + pruned1 + exit0)
    (hgain34 : gain34 = S4 + pruned4 + exit3)
    (hpruned1 : 0 ≤ pruned1)
    (hexit0 : 0 ≤ exit0)
    (hpruned4 : 0 ≤ pruned4)
    (hexit3 : 0 ≤ exit3)
    (hS3 : S3 ≤ gain23)
    (hcap4 : cap4loss
      = cap1loss + gain12 + gain23 + gain34) :
    S1 + gain12 + S3 + S4 ≤ cap4loss := by
  rw [hcap4, hcap1, hgain34]
  linarith

/-- (2) Restricted form: the `m i ≤ 6` restricted sum of a
nonnegative per-key summand whose total is the decomposed
`F4` is at most `cap4loss`.  Per-key heights `m i > 0`
are explicit, as in the delegate brief. -/
theorem f4_restricted_le_cap4 {nodes : Finset ι}
    {f m : ι → ℝ}
    {S1 gain12 S3 S4 gain23 gain34 pruned1 exit0 pruned4
      exit3 cap1loss cap4loss : ℝ}
    (hf : ∀ i ∈ nodes, 0 ≤ f i)
    (hm : ∀ i ∈ nodes, 0 < m i)
    (htotal : ∑ i ∈ nodes, f i = S1 + gain12 + S3 + S4)
    (hcap1 : cap1loss = S1 + pruned1 + exit0)
    (hgain34 : gain34 = S4 + pruned4 + exit3)
    (hpruned1 : 0 ≤ pruned1)
    (hexit0 : 0 ≤ exit0)
    (hpruned4 : 0 ≤ pruned4)
    (hexit3 : 0 ≤ exit3)
    (hS3 : S3 ≤ gain23)
    (hcap4 : cap4loss
      = cap1loss + gain12 + gain23 + gain34) :
    ∑ i ∈ nodes.filter (fun i => m i ≤ 6), f i
      ≤ cap4loss := by
  have _hm := hm
  refine le_trans (restricted_sum_le_total hf) ?_
  rw [htotal]
  exact f4_le_cap4 hcap1 hgain34 hpruned1 hexit0 hpruned4
    hexit3 hS3 hcap4

/-- (3) STEP form: a cap-loss step bound plus
`F n ≤ capKloss n` gives the `VaryingFloorIteration`
step `U (n+1) ≤ (1 - F n) * U n`.  `U n ≥ 0` is explicit:
without it the factor comparison reverses. -/
theorem step_of_cap {U F capKloss : ℕ → ℝ}
    (hU : ∀ n, 0 ≤ U n)
    (hF : ∀ n, F n ≤ capKloss n)
    (hF01 : ∀ n, 0 ≤ F n ∧ F n ≤ 1)
    (hstep : ∀ n, U (n + 1) ≤ (1 - capKloss n) * U n)
    (n : ℕ) :
    U (n + 1) ≤ (1 - F n) * U n := by
  have _hF01 := hF01 n
  refine le_trans (hstep n) ?_
  refine mul_le_mul_of_nonneg_right ?_ (hU n)
  have h := hF n
  linarith

/-- (3) Consumer corollary: cap-step bound plus divergent
floor-sum gives `U n → 0`, by landed
`tendsto_zero_of_sum_tendsto_atTop`. -/
theorem tendsto_zero_of_cap_step {U F capKloss : ℕ → ℝ}
    (hU : ∀ n, 0 ≤ U n)
    (hF : ∀ n, F n ≤ capKloss n)
    (hF01 : ∀ n, 0 ≤ F n ∧ F n ≤ 1)
    (hstep : ∀ n, U (n + 1) ≤ (1 - capKloss n) * U n)
    (hsum : Tendsto (fun n => ∑ i ∈ Finset.range n, F i)
      atTop atTop) :
    Tendsto U atTop (𝓝 0) :=
  tendsto_zero_of_sum_tendsto_atTop
    (fun n => (hF01 n).2) hU
    (fun n => step_of_cap hU hF hF01 hstep n) hsum

#print axioms lambda3_le_cap3
#print axioms lambda3_le_capLoss3
#print axioms f4_le_cap4
#print axioms f4_restricted_le_cap4
#print axioms step_of_cap
#print axioms tendsto_zero_of_cap_step

end CollatzConjecture.CapStepBridges
