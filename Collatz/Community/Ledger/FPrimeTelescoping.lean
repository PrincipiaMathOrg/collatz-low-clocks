import Mathlib

/-!
# F' cap3 floor telescoping: `Lambda + gain12 + S3 ≤ cap3 loss`
(delegate lean-f9c02990a9d1)

Source: thinking-b note n-e52bb743d1 §3: with
`F' := Lambda + gain12 + S3`, `gain12 = cap2 loss - cap1 loss`,
`S3 ≤ gain23 = cap3 loss - cap2 loss` and `Lambda ≤ cap1 loss`,
one gets `F' ≤ cap3 loss` for any Sigma-mod law (values
0.198550/0.195198 at T16/T20, capture 86.6%/78.5% of cap3 loss;
those census numbers are NOT formalized here). This file proves
the abstract finite accounting identity/inequality behind that
claim, extending the scope of lean-64cdb6cf417a (Lambda_2
telescoping: `U(root) - sum leaves = sum of local losses`)
without duplicating it: here the local losses are partitioned by
differ-count layer.

Model. `nodes : Finset ι` is the finite set of internal nodes of
the depth-`≤ 4` block tree (in the application, nodes at depth
`< 4`), `L i ≥ 0` is the local loss
`U i - sum of alive children U` at node `i` (nonnegativity is the
U-supermartingale hypothesis, stated explicitly where used), and
`db i ∈ {0,1,2,3}` is the differ-count of `i` (differs on the
path from the root to `i`, before `i`'s own step). Then

* `capLoss k = ∑_{db i < k} L i` is the cap-`k` loss: local
  losses at nodes expanded before the `k`-th differ;
* `layerLoss k = ∑_{db i = k} L i`, so
  `capLoss (k+1) = capLoss k + layerLoss k` exactly
  (`capLoss_succ`), `gain12 = layerLoss 1`
  (`gain12_eq_layer`), `gain23 = layerLoss 2`
  (`gain23_eq_layer`), and
  `cap3 = cap1 + gain12 + gain23` (`cap3_eq`);
* `s3Sum s P = ∑_{db i = 2, P i} s i` is `S3`: contraction terms
  `s i` at third-differ nodes (`db i = 2` and `P i`, where `P`
  encodes "differ step with `g i ≤ 0`" in the application), with
  `0 ≤ s i ≤ L i` there. Hence `S3 ≤ gain23`
  (`s3Sum_le_gain23`): the `db = 2` layer is exactly what cap3
  adds over cap2, and every other term in that layer is
  nonnegative. (This is the layer `S3` must live in for
  `F' ≤ cap3` to hold; a contraction term at a `db = 3` node
  would NOT be counted in cap3 loss.)

Main results, with `Lambda ≤ cap1 loss` as an explicit
hypothesis (in the application `Lambda ≤ Lambda+ ≤ cap1 loss`):
`fprime_le_cap3 : Lambda + gain12 + S3 ≤ cap3 loss`, and the
variant `f3_le_cap3 : S1 + gain12 + S3 ≤ cap3 loss` given
`S1 ≤ cap1 loss` (the `F3` reference variant of n-e52bb743d1).
Also `capLoss` monotonicity in the cap and `S3 ≥ 0` when
`s ≥ 0` on the third-differ set.

Contraction fractions. Where `s i` is instantiated as
`U i * lf i` with a differ loss fraction `lf`, the hypothesis
`m i > 0` is needed and is stated explicitly
(`fprime_le_cap3_of_lf`): `lfNeg p m = (2p-1)/m` is the
`g ≤ -1` fraction and `lfZero p m = (2p-1)*(m+1-p)/m` the
`g = 0` fraction (cf. `LambdaFloor.loss_frac_neg/zero`, from
`FirstDifferLoss.differ_loss_*`); both are `≥ 0` for
`1/2 < p` (application `p = log_3 2`) and `0 < m`
(`lfNeg_nonneg`, `lfZero_nonneg` needs also `p ≤ m + 1`, in
particular if `p < 1 ≤ m + 1`). The bound `U i * lf i ≤ L i`
itself (contraction part of the local loss, pruned-child part
nonnegative) remains an explicit hypothesis; no Sigma
realizability, census value, or uniform `inf F' > 0` is claimed.

Not claimed: uniform positivity of `F'` over restarts (that is
law-tracking / think-89e55dd252b0 + think-a64254a394f7), gain12
stability, S cover / StepOnS, pointwise `Q(B)`, callbacks,
ChartAsk.
-/

namespace CollatzConjecture.FPrimeTelescoping

variable {ι : Type*}

/-- Cap-`k` loss: sum of local losses `L i` over nodes with
differ-count `db i < k`. -/
def capLoss (nodes : Finset ι) (L : ι → ℝ) (db : ι → ℕ) (k : ℕ) : ℝ :=
  ∑ i ∈ nodes.filter (fun i => db i < k), L i

/-- Layer-`k` loss: sum of local losses over nodes with
differ-count exactly `k`. -/
def layerLoss (nodes : Finset ι) (L : ι → ℝ) (db : ι → ℕ) (k : ℕ) : ℝ :=
  ∑ i ∈ nodes.filter (fun i => db i = k), L i

/-- `gain12 = cap2 loss - cap1 loss` (n-e52bb743d1). -/
def gain12 (nodes : Finset ι) (L : ι → ℝ) (db : ι → ℕ) : ℝ :=
  capLoss nodes L db 2 - capLoss nodes L db 1

/-- `gain23 = cap3 loss - cap2 loss`. -/
def gain23 (nodes : Finset ι) (L : ι → ℝ) (db : ι → ℕ) : ℝ :=
  capLoss nodes L db 3 - capLoss nodes L db 2

/-- `S3`: contraction terms `s i` summed over third-differ
nodes, i.e. `db i = 2` and `P i` (`P` = differ step with
`g i ≤ 0` in the application). -/
def s3Sum (nodes : Finset ι) (s : ι → ℝ) (db : ι → ℕ)
    (P : ι → Prop) [DecidablePred P] : ℝ :=
  ∑ i ∈ nodes.filter (fun i => db i = 2 ∧ P i), s i

/-- Raising the cap by one adds exactly the next differ layer:
`capLoss (k+1) = capLoss k + layerLoss k`. No sign hypothesis
needed; this is pure finite accounting. -/
theorem capLoss_succ (nodes : Finset ι) (L : ι → ℝ) (db : ι → ℕ)
    (k : ℕ) :
    capLoss nodes L db (k + 1)
      = capLoss nodes L db k + layerLoss nodes L db k := by
  rw [capLoss, capLoss, layerLoss, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : db i < k
  · have h2 : db i < k + 1 := by omega
    have h3 : ¬ db i = k := by omega
    simp [h1, h2, h3]
  · by_cases h3 : db i = k
    · have h2 : db i < k + 1 := by omega
      simp [h1, h2, h3]
    · have h2 : ¬ db i < k + 1 := by omega
      simp [h1, h2, h3]

/-- `gain12` is exactly the `db = 1` layer loss. -/
theorem gain12_eq_layer (nodes : Finset ι) (L : ι → ℝ) (db : ι → ℕ) :
    gain12 nodes L db = layerLoss nodes L db 1 := by
  rw [gain12, show (2 : ℕ) = 1 + 1 from rfl, capLoss_succ]
  ring

/-- `gain23` is exactly the `db = 2` layer loss. -/
theorem gain23_eq_layer (nodes : Finset ι) (L : ι → ℝ) (db : ι → ℕ) :
    gain23 nodes L db = layerLoss nodes L db 2 := by
  rw [gain23, show (3 : ℕ) = 2 + 1 from rfl, capLoss_succ]
  ring

/-- Telescoping partition: `cap3 = cap1 + gain12 + gain23`. -/
theorem cap3_eq (nodes : Finset ι) (L : ι → ℝ) (db : ι → ℕ) :
    capLoss nodes L db 3
      = capLoss nodes L db 1 + gain12 nodes L db
        + gain23 nodes L db := by
  rw [gain12, gain23]; ring

/-- A layer loss is nonnegative when every local loss is
(U-supermartingale hypothesis `0 ≤ L i`). -/
theorem layerLoss_nonneg {nodes : Finset ι} {L : ι → ℝ} {db : ι → ℕ}
    (hL : ∀ i ∈ nodes, 0 ≤ L i) (k : ℕ) :
    0 ≤ layerLoss nodes L db k := by
  rw [layerLoss]
  exact Finset.sum_nonneg fun i hi =>
    hL i (Finset.mem_filter.mp hi).1

/-- Cap loss is monotone in the cap (under `0 ≤ L i`):
`cap1 ≤ cap2 ≤ cap3`. -/
theorem capLoss_mono {nodes : Finset ι} {L : ι → ℝ} {db : ι → ℕ}
    (hL : ∀ i ∈ nodes, 0 ≤ L i) {k : ℕ} :
    capLoss nodes L db k ≤ capLoss nodes L db (k + 1) := by
  rw [capLoss_succ]
  have hlayer : 0 ≤ layerLoss nodes L db k := layerLoss_nonneg hL k
  linarith

/-- `S3 ≤ gain23`: contraction terms at third-differ nodes
(`db i = 2`, `P i`) with `s i ≤ L i` there are bounded by the
whole `db = 2` layer, since the remaining layer terms are
nonnegative. -/
theorem s3Sum_le_gain23 {nodes : Finset ι} {L s : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P]
    (hL : ∀ i ∈ nodes, 0 ≤ L i)
    (hs : ∀ i ∈ nodes, db i = 2 → P i → s i ≤ L i) :
    s3Sum nodes s db P ≤ gain23 nodes L db := by
  rw [gain23_eq_layer, s3Sum, layerLoss, Finset.sum_filter,
    Finset.sum_filter]
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases h2 : db i = 2
  · by_cases hP : P i
    · simp [h2, hP, hs i hi h2 hP]
    · simp [h2, hP, hL i hi]
  · simp [h2]

/-- `S3 ≥ 0` when the contraction terms are nonnegative on the
third-differ set. -/
theorem s3Sum_nonneg {nodes : Finset ι} {s : ι → ℝ} {db : ι → ℕ}
    {P : ι → Prop} [DecidablePred P]
    (hs : ∀ i ∈ nodes, db i = 2 → P i → 0 ≤ s i) :
    0 ≤ s3Sum nodes s db P := by
  rw [s3Sum]
  exact Finset.sum_nonneg fun i hi =>
    hs i (Finset.mem_filter.mp hi).1
      (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2

/-- Main F' telescoping inequality (n-e52bb743d1):
`Lambda + gain12 + S3 ≤ cap3 loss`, given `Lambda ≤ cap1 loss`
(explicit hypothesis), local losses nonnegative, and
contraction terms `s i ≤ L i` at third-differ nodes. -/
theorem fprime_le_cap3 {nodes : Finset ι} {L s : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P] {Lambda : ℝ}
    (hL : ∀ i ∈ nodes, 0 ≤ L i)
    (hs : ∀ i ∈ nodes, db i = 2 → P i → s i ≤ L i)
    (hLambda : Lambda ≤ capLoss nodes L db 1) :
    Lambda + gain12 nodes L db + s3Sum nodes s db P
      ≤ capLoss nodes L db 3 := by
  have hS3 := s3Sum_le_gain23 hL hs
  rw [cap3_eq]
  linarith

/-- Variant with exact first-differ contraction `S1` in place
of `Lambda` (the `F3 := S1 + gain12 + S3` of n-e52bb743d1):
`S1 + gain12 + S3 ≤ cap3 loss` given `S1 ≤ cap1 loss`. -/
theorem f3_le_cap3 {nodes : Finset ι} {L s : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P] {S1 : ℝ}
    (hL : ∀ i ∈ nodes, 0 ≤ L i)
    (hs : ∀ i ∈ nodes, db i = 2 → P i → s i ≤ L i)
    (hS1 : S1 ≤ capLoss nodes L db 1) :
    S1 + gain12 nodes L db + s3Sum nodes s db P
      ≤ capLoss nodes L db 3 :=
  fprime_le_cap3 hL hs hS1

/-- Differ loss fraction at `g ≤ -1`: `(2p-1)/m`
(cf. `LambdaFloor.loss_frac_neg`). Requires `m > 0` to be
meaningful; nonnegativity is `lfNeg_nonneg`. -/
noncomputable def lfNeg (p m : ℝ) : ℝ := (2 * p - 1) / m

/-- Differ loss fraction at `g = 0`: `(2p-1)*(m+1-p)/m`
(cf. `LambdaFloor.loss_frac_zero`). -/
noncomputable def lfZero (p m : ℝ) : ℝ := (2 * p - 1) * (m + 1 - p) / m

theorem lfNeg_nonneg {p m : ℝ} (hp : 1 / 2 < p) (hm : 0 < m) :
    0 ≤ lfNeg p m := by
  rw [lfNeg]
  exact div_nonneg (by linarith) (le_of_lt hm)

theorem lfZero_nonneg {p m : ℝ} (hp : 1 / 2 < p) (hm : 0 < m)
    (hpm : p ≤ m + 1) :
    0 ≤ lfZero p m := by
  rw [lfZero]
  exact div_nonneg
    (mul_nonneg (by linarith) (by linarith)) (le_of_lt hm)

/-- F' inequality with contraction terms instantiated as
`U i * lf i`, where `lf i` is a differ loss fraction at node
`i`. The hypotheses `0 < m i` (needed for the fractions
`lfNeg`/`lfZero` above) and `U i * lf i ≤ L i` (contraction
part of the local loss) are explicit at every third-differ
node; nothing about `m i` is assumed silently. -/
theorem fprime_le_cap3_of_lf {nodes : Finset ι} {L U lf m : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P] {Lambda : ℝ}
    (hL : ∀ i ∈ nodes, 0 ≤ L i)
    (hm : ∀ i ∈ nodes, db i = 2 → P i → 0 < m i)
    (hs : ∀ i ∈ nodes, db i = 2 → P i → U i * lf i ≤ L i)
    (hLambda : Lambda ≤ capLoss nodes L db 1) :
    Lambda + gain12 nodes L db
        + s3Sum nodes (fun i => U i * lf i) db P
      ≤ capLoss nodes L db 3 := by
  have _ := hm
  exact fprime_le_cap3 hL hs hLambda

end CollatzConjecture.FPrimeTelescoping
