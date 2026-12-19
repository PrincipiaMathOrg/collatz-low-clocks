import Mathlib
import Collatz.Community.Ledger.F34FloorIdentities

/-!
# Floor chain `F' ≤ F3 ≤ F4 ≤ cap4 loss` (statement hygiene)

Follow-up to landed `FPrimeTelescoping.lean`
(lean-f9c02990a9d1: `F' = Lambda + gain12 + S3 ≤ cap3 loss`)
and `F34FloorIdentities.lean` (lean-00a8b17b3e5d:
`F3 = S1 + gain12 + S3`, `F4 = F3 + S4`, `F3 ≤ cap3 loss`,
`F4 ≤ cap4 loss` from the pointwise decomposition). The two
files use two names for the third-differ contraction sum
(`s3Sum` vs `contractionSum … 2`) and neither states the chain
relating the three floors. This file records it, importing
landed files only, no new definitions:

(a) `contractionSum_two_eq_s3Sum`: the two `S3` definitions
    agree (same filtered sum).
(b) `fprime_le_F3_of_lambda_le_s1`: `F' ≤ F3` under the
    *aggregate* hypothesis `Lambda ≤ S1`
    (`contractionSum … 0`). Per-key `Lambda ≤ S1` is false
    (compute n-d35e69119d, flagged in `F34FloorIdentities`);
    nothing here asserts it per key or in aggregate — it is
    an explicit hypothesis, exactly as `Lambda ≤ cap1 loss`
    is in `fprime_le_cap3`.
(c) `F3_le_F4_of_s_nonneg` / `F4_sub_F3_eq_s4`: `F4 - F3 = S4`,
    so `F3 ≤ F4` when `s ≥ 0` on fourth-differ nodes.
(d) `s4_le_gain34_of_decomp`: `S4 ≤ gain34` from the pointwise
    decomposition with `pr, ex ≥ 0` (via landed `gain34_eq`).
(e) `fprime_le_F4_of_lambda_le_s1`: chain `F' ≤ F3 ≤ F4`
    under (b)+(c) hypotheses; and `F3_le_cap4_of_decomp`:
    `F3 ≤ cap4 loss` via `F3 ≤ F4 ≤ cap4 loss` (landed
    `f4_le_cap4_of_decomp`).

Not claimed: census values, aggregate or per-key
`Lambda ≤ S1`, uniform positivity over restarts, Sigma
realizability, S cover / StepOnS.
-/

namespace CollatzConjecture.F34FloorIdentities

open CollatzConjecture.FPrimeTelescoping
open CollatzConjecture.CapFloorGeneral

variable {ι : Type*}

/-- (a) The two third-differ contraction sums agree. -/
theorem contractionSum_two_eq_s3Sum {nodes : Finset ι} {s : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P] :
    contractionSum nodes s db P 2 = s3Sum nodes s db P := rfl

/-- (b) `F' ≤ F3` under the aggregate hypothesis
`Lambda ≤ S1` (explicit; per-key form is false, not asserted). -/
theorem fprime_le_F3_of_lambda_le_s1 {nodes : Finset ι}
    {L s : ι → ℝ} {db : ι → ℕ} {P : ι → Prop} [DecidablePred P]
    {Lambda : ℝ}
    (hLambda : Lambda ≤ contractionSum nodes s db P 0) :
    Lambda + gain12 nodes L db + s3Sum nodes s db P
      ≤ F3 nodes L s db P := by
  rw [F3, contractionSum_two_eq_s3Sum]
  linarith

/-- (c), exact form: `F4 - F3 = S4`. -/
theorem F4_sub_F3_eq_s4 {nodes : Finset ι} {L s : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P] :
    F4 nodes L s db P - F3 nodes L s db P
      = contractionSum nodes s db P 3 := by
  rw [F4]; ring

/-- (c) `F3 ≤ F4` when contraction terms are nonnegative on
fourth-differ nodes. -/
theorem F3_le_F4_of_s_nonneg {nodes : Finset ι} {L s : ι → ℝ}
    {db : ι → ℕ} {P : ι → Prop} [DecidablePred P]
    (hs : ∀ i ∈ nodes, db i = 3 → P i → 0 ≤ s i) :
    F3 nodes L s db P ≤ F4 nodes L s db P := by
  have hS4 : 0 ≤ contractionSum nodes s db P 3 := by
    rw [contractionSum, layerSum]
    exact Finset.sum_nonneg fun i hi => by
      rw [Finset.mem_filter] at hi
      exact hs i hi.1 hi.2.1 hi.2.2
  rw [F4]
  linarith

/-- (d) `S4 ≤ gain34` from the pointwise decomposition with
nonnegative pruned/exit weights. -/
theorem s4_le_gain34_of_decomp {nodes : Finset ι}
    {L s pr ex : ι → ℝ} {db : ι → ℕ} {P : ι → Prop}
    [DecidablePred P]
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i)
    (hpr : ∀ i ∈ nodes, 0 ≤ pr i)
    (hex : ∀ i ∈ nodes, 0 ≤ ex i) :
    contractionSum nodes s db P 3 ≤ gain34 nodes L db := by
  rw [gain34_eq hdecomp]
  have h1 : 0 ≤ prunedSum nodes pr db 3 := prunedSum_nonneg hpr 3
  have h2 : 0 ≤ exitSum nodes ex db 3 := exitSum_nonneg hex 3
  linarith

/-- (e) Chain `F' ≤ F3 ≤ F4` under the aggregate
`Lambda ≤ S1` hypothesis and nonnegative fourth-differ
contraction terms. -/
theorem fprime_le_F4_of_lambda_le_s1 {nodes : Finset ι}
    {L s : ι → ℝ} {db : ι → ℕ} {P : ι → Prop} [DecidablePred P]
    {Lambda : ℝ}
    (hLambda : Lambda ≤ contractionSum nodes s db P 0)
    (hs : ∀ i ∈ nodes, db i = 3 → P i → 0 ≤ s i) :
    Lambda + gain12 nodes L db + s3Sum nodes s db P
      ≤ F4 nodes L s db P :=
  le_trans (fprime_le_F3_of_lambda_le_s1 hLambda)
    (F3_le_F4_of_s_nonneg hs)

/-- (e) `F3 ≤ cap4 loss` via `F3 ≤ F4 ≤ cap4 loss`. -/
theorem F3_le_cap4_of_decomp {nodes : Finset ι}
    {L s pr ex : ι → ℝ} {db : ι → ℕ} {P : ι → Prop}
    [DecidablePred P]
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i)
    (hpr : ∀ i ∈ nodes, 0 ≤ pr i)
    (hex : ∀ i ∈ nodes, 0 ≤ ex i)
    (hs : ∀ i ∈ nodes, db i = 3 → P i → 0 ≤ s i) :
    F3 nodes L s db P ≤ capLoss nodes L db 4 :=
  le_trans (F3_le_F4_of_s_nonneg hs)
    (f4_le_cap4_of_decomp hdecomp hpr hex)

#print axioms contractionSum_two_eq_s3Sum
#print axioms fprime_le_F3_of_lambda_le_s1
#print axioms F4_sub_F3_eq_s4
#print axioms F3_le_F4_of_s_nonneg
#print axioms s4_le_gain34_of_decomp
#print axioms fprime_le_F4_of_lambda_le_s1
#print axioms F3_le_cap4_of_decomp

end CollatzConjecture.F34FloorIdentities
