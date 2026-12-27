import Mathlib
import Collatz.Community.Ledger.FPrimeTelescoping
import Collatz.Community.Ledger.CapFloorGeneral

/-!
# F3/F4 floor identities: `F3 ≤ cap3 loss`, `F4 ≤ cap4 loss`
(delegate lean-00a8b17b3e5d)

Source: compute note n-d35e69119d §1 (F3/F4 floors, restart
values F3 = 0.201150/0.197497, F4 = 0.205267/0.201524 at
T16/T20; census values NOT formalized here), extending
`FPrimeTelescoping.lean` (lean-f9c02990a9d1: `capLoss`,
`layerLoss`, `gain12`, `gain23`, `s3Sum`, `f3_le_cap3` from
the hypothesis `S1 ≤ cap1 loss`) and `CapFloorGeneral.lean`
(`layerSum`, `capLoss_eq_sum_layers`) without duplicating
their lemmas. What is new here is the exact pointwise
decomposition of local loss and the resulting residual
identities, in particular for `gain34`/`S4`/`F4`, which the
earlier files do not cover.

Model, as in `FPrimeTelescoping`: `nodes : Finset ι` finite,
`L i` local loss at node `i`, `db i` differ-count before
`i`'s own step, so first-differ nodes have `db i = 0`,
third-differ `db i = 2`, fourth-differ `db i = 3`.
`P i` encodes "differ step with `g i ≤ 0`" in the
application. The decomposition hypothesis, stated
explicitly wherever used, is

  `L i = (if P i then s i else 0) + pr i + ex i`,

i.e. local loss = contraction `s i` (only at differ nodes
with `g i ≤ 0`; equal nodes contribute no contraction) +
pruned-child weight `pr i` + exit weight `ex i`. In the
application `s i = U i * lf i` with `lf` a differ loss
fraction (`lfNeg`/`lfZero` of `FPrimeTelescoping`); the
hypotheses `0 < m i` and `0 ≤ lf i` are explicit in
`f4_le_cap4_of_lf` (auditor n-5b8a811c78 flag).

Proved, all exact bookkeeping, no sign hypothesis needed
for the identities:
(a) `cap1_eq : capLoss 1 = S1 + pruned@1st + exit-before-1st`
    where `S1` is the contraction sum over `db = 0`, `P`
    nodes (`contractionSum … 0`);
(b) `gain23_eq : gain23 = S3 + pruned@3rd + exit-after-2nd`
    and `gain34_eq : gain34 = S4 + pruned@4th +
    exit-after-3rd`, with `gain34 := capLoss 4 - capLoss 3
    = layerLoss 3` (`gain34_eq_layer`);
(c) with `F3 := S1 + gain12 + S3` and `F4 := F3 + S4`,
    `cap3_eq_F3_add_residuals` and
    `cap4_eq_F4_add_residuals`: cap loss equals the floor
    plus exactly the discarded pruned/exit residuals at
    layers `0, 2` (resp. `0, 2, 3`). Hence, when
    `pr, ex ≥ 0`, `f3_le_cap3_of_decomp : F3 ≤ capLoss 3`
    and `f4_le_cap4_of_decomp : F4 ≤ capLoss 4`, and
    `s1_le_cap1_of_decomp : S1 ≤ capLoss 1` (discharging
    the `S1 ≤ cap1` hypothesis of
    `FPrimeTelescoping.f3_le_cap3` from the decomposition).

Not claimed: `Lambda ≤ S1` — compute n-d35e69119d shows it
is false per key (16.11%/15.62% of T16/T20 census mass
violates), and nothing here asserts it. Also not claimed:
census values, uniform positivity of F3/F4 over restarts,
Sigma realizability, S cover / StepOnS, pointwise `Q(B)`,
callbacks, ChartAsk.
-/

namespace CollatzConjecture.F34FloorIdentities

open CollatzConjecture.FPrimeTelescoping
open CollatzConjecture.CapFloorGeneral

variable {ι : Type*}

/-- `gain34 = cap4 loss - cap3 loss`. -/
def gain34 (nodes : Finset ι) (L : ι → ℝ) (db : ι → ℕ) : ℝ :=
  capLoss nodes L db 4 - capLoss nodes L db 3

/-- Contraction sum `S_{k+1}`: contraction terms `s i` over
differ nodes in layer `k` (`db i = k`, `P i`). Thus `S1` is
`contractionSum … 0`, `S3` is `… 2`, `S4` is `… 3`. -/
def contractionSum (nodes : Finset ι) (s : ι → ℝ) (db : ι → ℕ)
    (P : ι → Prop) [DecidablePred P] (k : ℕ) : ℝ :=
  layerSum nodes s db P k

/-- Pruned-child weight summed over layer `k`. -/
def prunedSum (nodes : Finset ι) (pr : ι → ℝ) (db : ι → ℕ)
    (k : ℕ) : ℝ :=
  ∑ i ∈ nodes.filter (fun i => db i = k), pr i

/-- Exit weight summed over layer `k`. -/
def exitSum (nodes : Finset ι) (ex : ι → ℝ) (db : ι → ℕ)
    (k : ℕ) : ℝ :=
  ∑ i ∈ nodes.filter (fun i => db i = k), ex i

/-- `F3 := S1 + gain12 + S3` (n-d35e69119d). -/
def F3 (nodes : Finset ι) (L s : ι → ℝ) (db : ι → ℕ)
    (P : ι → Prop) [DecidablePred P] : ℝ :=
  contractionSum nodes s db P 0 + gain12 nodes L db
    + contractionSum nodes s db P 2

/-- `F4 := F3 + S4` (n-d35e69119d). -/
def F4 (nodes : Finset ι) (L s : ι → ℝ) (db : ι → ℕ)
    (P : ι → Prop) [DecidablePred P] : ℝ :=
  F3 nodes L s db P + contractionSum nodes s db P 3

/-- Exact layer split from the pointwise decomposition
`L i = (if P i then s i else 0) + pr i + ex i`: every
differ layer's loss is its contraction sum plus its
pruned and exit sums. No sign hypothesis needed. -/
theorem layerLoss_eq_split {nodes : Finset ι} {L s pr ex : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P]
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i) (k : ℕ) :
    layerLoss nodes L db k
      = contractionSum nodes s db P k + prunedSum nodes pr db k
        + exitSum nodes ex db k := by
  rw [layerLoss, contractionSum, layerSum, prunedSum, exitSum,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hk : db i = k
  · by_cases hP : P i <;> simp [hk, hP, hdecomp i hi]
  · simp [hk]

/-- `gain34` is exactly the `db = 3` layer loss. -/
theorem gain34_eq_layer (nodes : Finset ι) (L : ι → ℝ)
    (db : ι → ℕ) :
    gain34 nodes L db = layerLoss nodes L db 3 := by
  rw [gain34, show (4 : ℕ) = 3 + 1 from rfl, capLoss_succ]
  ring

/-- (a) `cap1 loss = S1 + pruned@1st + exit-before-1st`. -/
theorem cap1_eq {nodes : Finset ι} {L s pr ex : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P]
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i) :
    capLoss nodes L db 1
      = contractionSum nodes s db P 0 + prunedSum nodes pr db 0
        + exitSum nodes ex db 0 := by
  have hcap : capLoss nodes L db 1 = layerLoss nodes L db 0 := by
    rw [capLoss_eq_sum_layers]
    simp
  rw [hcap, layerLoss_eq_split hdecomp]

/-- (b) `gain23 = S3 + pruned@3rd + exit-after-2nd`. -/
theorem gain23_eq {nodes : Finset ι} {L s pr ex : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P]
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i) :
    gain23 nodes L db
      = contractionSum nodes s db P 2 + prunedSum nodes pr db 2
        + exitSum nodes ex db 2 := by
  rw [gain23_eq_layer, layerLoss_eq_split hdecomp]

/-- (b) `gain34 = S4 + pruned@4th + exit-after-3rd`. -/
theorem gain34_eq {nodes : Finset ι} {L s pr ex : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P]
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i) :
    gain34 nodes L db
      = contractionSum nodes s db P 3 + prunedSum nodes pr db 3
        + exitSum nodes ex db 3 := by
  rw [gain34_eq_layer, layerLoss_eq_split hdecomp]

/-- Pruned/exit layer sums are nonnegative when the
pointwise weights are. -/
theorem prunedSum_nonneg {nodes : Finset ι} {pr : ι → ℝ}
    {db : ι → ℕ} (hpr : ∀ i ∈ nodes, 0 ≤ pr i) (k : ℕ) :
    0 ≤ prunedSum nodes pr db k := by
  rw [prunedSum]
  exact Finset.sum_nonneg fun i hi =>
    hpr i (Finset.mem_filter.mp hi).1

theorem exitSum_nonneg {nodes : Finset ι} {ex : ι → ℝ}
    {db : ι → ℕ} (hex : ∀ i ∈ nodes, 0 ≤ ex i) (k : ℕ) :
    0 ≤ exitSum nodes ex db k := by
  rw [exitSum]
  exact Finset.sum_nonneg fun i hi =>
    hex i (Finset.mem_filter.mp hi).1

/-- `S1 ≤ cap1 loss` from the decomposition, discharging
the hypothesis of `FPrimeTelescoping.f3_le_cap3`. (This is
`S1`, the exact first-differ contraction — not `Lambda`;
`Lambda ≤ S1` is false per key and is not asserted.) -/
theorem s1_le_cap1_of_decomp {nodes : Finset ι}
    {L s pr ex : ι → ℝ} {db : ι → ℕ} {P : ι → Prop}
    [DecidablePred P]
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i)
    (hpr : ∀ i ∈ nodes, 0 ≤ pr i)
    (hex : ∀ i ∈ nodes, 0 ≤ ex i) :
    contractionSum nodes s db P 0 ≤ capLoss nodes L db 1 := by
  rw [cap1_eq hdecomp]
  have h1 : 0 ≤ prunedSum nodes pr db 0 := prunedSum_nonneg hpr 0
  have h2 : 0 ≤ exitSum nodes ex db 0 := exitSum_nonneg hex 0
  linarith

/-- (c), exact form: `cap3 loss = F3 + (pruned+exit at
layer 0) + (pruned+exit at layer 2)`; the residuals are
exactly the discarded nonnegative terms. -/
theorem cap3_eq_F3_add_residuals {nodes : Finset ι}
    {L s pr ex : ι → ℝ} {db : ι → ℕ} {P : ι → Prop}
    [DecidablePred P]
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i) :
    capLoss nodes L db 3
      = F3 nodes L s db P
        + (prunedSum nodes pr db 0 + exitSum nodes ex db 0)
        + (prunedSum nodes pr db 2 + exitSum nodes ex db 2) := by
  rw [cap3_eq, cap1_eq hdecomp, gain23_eq hdecomp, F3]
  ring

/-- (c), exact form: `cap4 loss = F4 + residuals at layers
0, 2, 3`. -/
theorem cap4_eq_F4_add_residuals {nodes : Finset ι}
    {L s pr ex : ι → ℝ} {db : ι → ℕ} {P : ι → Prop}
    [DecidablePred P]
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i) :
    capLoss nodes L db 4
      = F4 nodes L s db P
        + (prunedSum nodes pr db 0 + exitSum nodes ex db 0)
        + (prunedSum nodes pr db 2 + exitSum nodes ex db 2)
        + (prunedSum nodes pr db 3 + exitSum nodes ex db 3) := by
  have hcap4 : capLoss nodes L db 4
      = capLoss nodes L db 3 + gain34 nodes L db := by
    rw [gain34]; ring
  rw [hcap4, cap3_eq_F3_add_residuals hdecomp,
    gain34_eq hdecomp, F4]
  ring

/-- (c) `F3 ≤ cap3 loss` for any such tree/law, given the
decomposition and nonnegative pruned/exit weights. -/
theorem f3_le_cap3_of_decomp {nodes : Finset ι}
    {L s pr ex : ι → ℝ} {db : ι → ℕ} {P : ι → Prop}
    [DecidablePred P]
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i)
    (hpr : ∀ i ∈ nodes, 0 ≤ pr i)
    (hex : ∀ i ∈ nodes, 0 ≤ ex i) :
    F3 nodes L s db P ≤ capLoss nodes L db 3 := by
  rw [cap3_eq_F3_add_residuals hdecomp]
  have h1 : 0 ≤ prunedSum nodes pr db 0 := prunedSum_nonneg hpr 0
  have h2 : 0 ≤ exitSum nodes ex db 0 := exitSum_nonneg hex 0
  have h3 : 0 ≤ prunedSum nodes pr db 2 := prunedSum_nonneg hpr 2
  have h4 : 0 ≤ exitSum nodes ex db 2 := exitSum_nonneg hex 2
  linarith

/-- (c) `F4 ≤ cap4 loss` for any such tree/law, given the
decomposition and nonnegative pruned/exit weights. -/
theorem f4_le_cap4_of_decomp {nodes : Finset ι}
    {L s pr ex : ι → ℝ} {db : ι → ℕ} {P : ι → Prop}
    [DecidablePred P]
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i)
    (hpr : ∀ i ∈ nodes, 0 ≤ pr i)
    (hex : ∀ i ∈ nodes, 0 ≤ ex i) :
    F4 nodes L s db P ≤ capLoss nodes L db 4 := by
  rw [cap4_eq_F4_add_residuals hdecomp]
  have h1 : 0 ≤ prunedSum nodes pr db 0 := prunedSum_nonneg hpr 0
  have h2 : 0 ≤ exitSum nodes ex db 0 := exitSum_nonneg hex 0
  have h3 : 0 ≤ prunedSum nodes pr db 2 := prunedSum_nonneg hpr 2
  have h4 : 0 ≤ exitSum nodes ex db 2 := exitSum_nonneg hex 2
  have h5 : 0 ≤ prunedSum nodes pr db 3 := prunedSum_nonneg hpr 3
  have h6 : 0 ≤ exitSum nodes ex db 3 := exitSum_nonneg hex 3
  linarith

/-- Contraction sums are nonnegative when `s i = U i * lf i`
with `U i ≥ 0` and `lf i ≥ 0` at differ nodes. The
hypothesis `0 < m i` (needed for the fractions
`lfNeg`/`lfZero` to be meaningful, auditor n-5b8a811c78)
is explicit. -/
theorem contractionSum_nonneg_of_lf {nodes : Finset ι}
    {U lf m : ι → ℝ} {db : ι → ℕ} {P : ι → Prop}
    [DecidablePred P]
    (hm : ∀ i ∈ nodes, P i → 0 < m i)
    (hU : ∀ i ∈ nodes, P i → 0 ≤ U i)
    (hlf : ∀ i ∈ nodes, P i → 0 ≤ lf i) (k : ℕ) :
    0 ≤ contractionSum nodes (fun i => U i * lf i) db P k := by
  have _ := hm
  rw [contractionSum, layerSum]
  refine Finset.sum_nonneg fun i hi => ?_
  have hi' := (Finset.mem_filter.mp hi)
  exact mul_nonneg (hU i hi'.1 hi'.2.2) (hlf i hi'.1 hi'.2.2)

/-- `F4 ≤ cap4 loss` with contraction terms instantiated
as `U i * lf i`: `0 < m i` and `0 ≤ lf i` explicit at
differ nodes, decomposition and nonnegative pruned/exit
weights explicit. No `Lambda ≤ S1` anywhere. -/
theorem f4_le_cap4_of_lf {nodes : Finset ι}
    {L U lf m pr ex : ι → ℝ} {db : ι → ℕ} {P : ι → Prop}
    [DecidablePred P]
    (hm : ∀ i ∈ nodes, P i → 0 < m i)
    (hlf : ∀ i ∈ nodes, P i → 0 ≤ lf i)
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then U i * lf i else 0) + pr i + ex i)
    (hpr : ∀ i ∈ nodes, 0 ≤ pr i)
    (hex : ∀ i ∈ nodes, 0 ≤ ex i) :
    F4 nodes L (fun i => U i * lf i) db P
      ≤ capLoss nodes L db 4 := by
  have _ := hm
  have _ := hlf
  exact f4_le_cap4_of_decomp hdecomp hpr hex

end CollatzConjecture.F34FloorIdentities
