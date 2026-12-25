import Mathlib
import Collatz.Community.Ledger.FPrimeTelescoping

/-!
# General cap floor: layer-by-layer contraction sums below cap loss
(follow-up to lean-f9c02990a9d1)

`FPrimeTelescoping.lean` (landed b5d96915) proved the cap3
instance `Lambda + gain12 + S3 ≤ cap3 loss` from
`Lambda ≤ cap1 loss`, `gain12 = layerLoss 1` and
`S3 ≤ gain23 = layerLoss 2` (thinking-b n-e52bb743d1). This
file proves the general layer accounting of which that, the
`F2 := S1 + gain12 ≤ cap2 loss` variant, and
`Lambda_3* := Lambda + S2 + S3 ≤ cap3 loss` are instances, so
future cap-`k` floors (cap4, deeper differ layers) do not need
new telescoping arguments.

With `capLoss`/`layerLoss` as in `FPrimeTelescoping`
(`capLoss k = ∑_{db<k} L`, `layerLoss k = ∑_{db=k} L`):

(1) `capLoss_add_layers`: for any `k n`,
    `capLoss (k+n) = capLoss k + ∑_{j<n} layerLoss (k+j)`,
    by induction from `capLoss_succ`. In particular
    `capLoss_eq_sum_layers : capLoss n = ∑_{j<n} layerLoss j`
    (since `capLoss 0 = 0`, `capLoss_zero`).
(2) `layerSum_le_layerLoss`: a contraction sum over a subset
    `P` of layer `k` with `s i ≤ L i` there is `≤ layerLoss k`
    (generalizes `s3Sum_le_gain23`, which is the `k = 2` case
    composed with `gain23_eq_layer`).
(3) `floor_le_capLoss`: if `Lambda ≤ capLoss k` and each term
    `t j ≤ layerLoss (k+j)` for `j < n`, then
    `Lambda + ∑_{j<n} t j ≤ capLoss (k+n)`. Terms may be full
    layers (like `gain12`) or contraction subsets (like `S3`)
    interchangeably.
(4) Instances: `f2_le_cap2 : S1 + gain12 ≤ cap2 loss` given
    `S1 ≤ cap1 loss` (the `F2` of n-e52bb743d1, capture
    90.27%/82.64% of cap2 loss at T16/T20, census values not
    formalized), and `lambda3star_le_cap3 :
    Lambda + S2 + S3 ≤ cap3 loss` given `Lambda ≤ cap1 loss`
    and contraction sums `S2`/`S3` over subsets of layers
    `1`/`2` with `s i ≤ L i` (the `Lambda_3*` of
    n-e52bb743d1 §1(a), `≤ cap3 loss` for any Sigma-mod law).

Not claimed: any uniform positivity of these floors over
census restarts (law-tracking), Sigma realizability of the
`Lambda ≤ cap1` / `s ≤ L` inputs, S cover / StepOnS,
pointwise `Q(B)`, callbacks, ChartAsk.
-/

namespace CollatzConjecture.CapFloorGeneral

open CollatzConjecture.FPrimeTelescoping

variable {ι : Type*}

/-- Contraction sum over a subset `P` of differ layer `k`. -/
def layerSum (nodes : Finset ι) (s : ι → ℝ) (db : ι → ℕ)
    (P : ι → Prop) [DecidablePred P] (k : ℕ) : ℝ :=
  ∑ i ∈ nodes.filter (fun i => db i = k ∧ P i), s i

/-- `capLoss 0 = 0`: no node has differ-count `< 0`. -/
theorem capLoss_zero (nodes : Finset ι) (L : ι → ℝ) (db : ι → ℕ) :
    capLoss nodes L db 0 = 0 := by
  rw [capLoss]
  simp

/-- General telescoping: raising the cap from `k` to `k+n`
adds exactly layers `k, …, k+n-1`. -/
theorem capLoss_add_layers (nodes : Finset ι) (L : ι → ℝ)
    (db : ι → ℕ) (k : ℕ) :
    ∀ n : ℕ, capLoss nodes L db (k + n)
      = capLoss nodes L db k
        + ∑ j ∈ Finset.range n, layerLoss nodes L db (k + j) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show k + (n + 1) = (k + n) + 1 from by ring,
        capLoss_succ, ih, Finset.sum_range_succ]
      ring

/-- Cap loss is the sum of the layers below it:
`capLoss n = ∑_{j<n} layerLoss j`. -/
theorem capLoss_eq_sum_layers (nodes : Finset ι) (L : ι → ℝ)
    (db : ι → ℕ) (n : ℕ) :
    capLoss nodes L db n
      = ∑ j ∈ Finset.range n, layerLoss nodes L db j := by
  have h := capLoss_add_layers nodes L db 0 n
  simpa [capLoss_zero] using h

/-- A contraction sum over a subset of layer `k`, with
`s i ≤ L i` there and local losses nonnegative, is at most
the whole layer loss. Generalizes `s3Sum_le_gain23`. -/
theorem layerSum_le_layerLoss {nodes : Finset ι} {L s : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P] {k : ℕ}
    (hL : ∀ i ∈ nodes, 0 ≤ L i)
    (hs : ∀ i ∈ nodes, db i = k → P i → s i ≤ L i) :
    layerSum nodes s db P k ≤ layerLoss nodes L db k := by
  rw [layerSum, layerLoss, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases hk : db i = k
  · by_cases hP : P i
    · simp [hk, hP, hs i hi hk hP]
    · simp [hk, hP, hL i hi]
  · simp [hk]

/-- General cap floor: a base floor `Lambda ≤ capLoss k` plus
one term per layer `k, …, k+n-1`, each term at most its layer
loss (full layer or contraction subset), stays below
`capLoss (k+n)`. -/
theorem floor_le_capLoss {nodes : Finset ι} {L : ι → ℝ}
    {db : ι → ℕ} {Lambda : ℝ} {t : ℕ → ℝ} {k n : ℕ}
    (hLambda : Lambda ≤ capLoss nodes L db k)
    (ht : ∀ j, j < n → t j ≤ layerLoss nodes L db (k + j)) :
    Lambda + ∑ j ∈ Finset.range n, t j
      ≤ capLoss nodes L db (k + n) := by
  rw [capLoss_add_layers]
  have hsum : ∑ j ∈ Finset.range n, t j
      ≤ ∑ j ∈ Finset.range n, layerLoss nodes L db (k + j) :=
    Finset.sum_le_sum fun j hj =>
      ht j (Finset.mem_range.mp hj)
  linarith

/-- `F2` instance (n-e52bb743d1): `S1 + gain12 ≤ cap2 loss`
given `S1 ≤ cap1 loss`. -/
theorem f2_le_cap2 {nodes : Finset ι} {L : ι → ℝ} {db : ι → ℕ}
    {S1 : ℝ}
    (hS1 : S1 ≤ capLoss nodes L db 1) :
    S1 + gain12 nodes L db ≤ capLoss nodes L db 2 := by
  rw [gain12_eq_layer, show (2 : ℕ) = 1 + 1 from rfl, capLoss_succ]
  linarith

/-- `Lambda_3*` instance (n-e52bb743d1 §1(a)):
`Lambda + S2 + S3 ≤ cap3 loss` given `Lambda ≤ cap1 loss`
and contraction sums over subsets of layers `1` and `2`
with `s i ≤ L i` there. -/
theorem lambda3star_le_cap3 {nodes : Finset ι} {L s : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P] {Lambda : ℝ}
    (hL : ∀ i ∈ nodes, 0 ≤ L i)
    (hs : ∀ i ∈ nodes, db i = 1 ∨ db i = 2 → P i → s i ≤ L i)
    (hLambda : Lambda ≤ capLoss nodes L db 1) :
    Lambda + layerSum nodes s db P 1 + layerSum nodes s db P 2
      ≤ capLoss nodes L db 3 := by
  have h2 : layerSum nodes s db P 1 ≤ layerLoss nodes L db 1 :=
    layerSum_le_layerLoss hL
      (fun i hi hk hP => hs i hi (Or.inl hk) hP)
  have h3 : layerSum nodes s db P 2 ≤ layerLoss nodes L db 2 :=
    layerSum_le_layerLoss hL
      (fun i hi hk hP => hs i hi (Or.inr hk) hP)
  have hcap : capLoss nodes L db 3
      = capLoss nodes L db 1 + layerLoss nodes L db 1
        + layerLoss nodes L db 2 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, capLoss_add_layers]
    simp [Finset.sum_range_succ]
    ring
  rw [hcap]
  linarith

end CollatzConjecture.CapFloorGeneral
