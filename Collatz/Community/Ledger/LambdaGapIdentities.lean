import Mathlib

/-!
# Gap identities `Lambda_k - F'` and the `v = 0` keywise bound
(lean-d lane; `lean-567dfe33b15f`, compute note `n-5ca93eeda6`)

Per key, the census coefficients decompose as
`F' = Lambda + gain12 + S3`, `Lambda_2 = Lambda + E0 + S2`,
`Lambda_3 = Lambda_2 + S3` (definitions `n-8a82160110` /
`n-42e537762f`).  No landed Lean definition of the per-key
`Lambda`/`E0`/`S2` coefficients exists yet, so — rather than
landing competing definitions — the decompositions enter as
explicit equation hypotheses on real coefficients, and this
file proves the exact algebra the bridge consumer
(`think-8e65db6c725e`) needs:

* `lambda2_sub_fprime`: `Lambda_2 - F' = E0 + S2 - gain12 - S3`;
* `lambda3_sub_fprime`: `Lambda_3 - F' = E0 + S2 - gain12`;
* exact thresholds `lambda3_le_fprime_iff`
  (`Lambda_3 ≤ F' ↔ E0 + S2 ≤ gain12`) and
  `lambda2_le_fprime_iff`
  (`Lambda_2 ≤ F' ↔ E0 + S2 ≤ gain12 + S3`) — so a keywise
  violation is exactly `E0 + S2 > gain12`, matching the census
  driver (`E0`, compute `n-5ca93eeda6`);
* `v = 0` keywise bound: under the precise hypotheses
  `E0 = 0` (definitional in the census encoding, `E0` requires
  `v ≥ 1`), `S2 ≤ gain12`, and `0 ≤ S3`, both
  `Lambda_3 ≤ F'` and `Lambda_2 ≤ F'` hold on that key.
  Whether `S2 ≤ gain12` on `v = 0` keys follows from the
  tree/DP definitions is NOT proved here; it is handed back
  as a thinking task.  Census evidence (violating mass exactly
  `0` on `v = 0` at T16/T20) is not a proof and is not cited
  as one.
* finite-sum forms over a key set: the summed gap identity,
  the summed `v = 0` bound `∑ Lambda_3 ≤ ∑ F'` over
  `v = 0` keys, and the resulting floor transfer (a floor on
  the `v = 0` `Lambda_3` sum is a floor on the `v = 0` `F'`
  sum).

Aggregate `Lambda_k ≤ F'` for arbitrary restart laws is false
(violating keys exist, `n-5ca93eeda6`) and is not claimed; the
bridge still needs a law hypothesis plus the `v = 0` DP step.
No census value, Sigma realizability, `S` cover / `StepOnS` /
pointwise `Q(B)` / callbacks claim.  Named consumer:
`think-8e65db6c725e` exact step bridges for
`VaryingFloorIteration` / `UniformFloorIteration`.
-/

namespace CollatzConjecture.LambdaGapIdentities

variable {ι : Type*}

/-- Exact gap identity for `Lambda_2`. -/
theorem lambda2_sub_fprime {Lambda gain12 S3 E0 S2 F' Lambda2 : ℝ}
    (hF' : F' = Lambda + gain12 + S3)
    (hLambda2 : Lambda2 = Lambda + E0 + S2) :
    Lambda2 - F' = E0 + S2 - gain12 - S3 := by
  rw [hF', hLambda2]; ring

/-- Exact gap identity for `Lambda_3 = Lambda_2 + S3`. -/
theorem lambda3_sub_fprime {Lambda gain12 S3 E0 S2 F' Lambda2
    Lambda3 : ℝ}
    (hF' : F' = Lambda + gain12 + S3)
    (hLambda2 : Lambda2 = Lambda + E0 + S2)
    (hLambda3 : Lambda3 = Lambda2 + S3) :
    Lambda3 - F' = E0 + S2 - gain12 := by
  rw [hLambda3, hLambda2, hF']; ring

/-- Exact threshold: `Lambda_3 ≤ F'` iff `E0 + S2 ≤ gain12`. -/
theorem lambda3_le_fprime_iff {Lambda gain12 S3 E0 S2 F' Lambda2
    Lambda3 : ℝ}
    (hF' : F' = Lambda + gain12 + S3)
    (hLambda2 : Lambda2 = Lambda + E0 + S2)
    (hLambda3 : Lambda3 = Lambda2 + S3) :
    Lambda3 ≤ F' ↔ E0 + S2 ≤ gain12 := by
  have h := lambda3_sub_fprime hF' hLambda2 hLambda3
  constructor <;> intro hle <;> linarith

/-- Exact threshold: `Lambda_2 ≤ F'` iff
`E0 + S2 ≤ gain12 + S3`. -/
theorem lambda2_le_fprime_iff {Lambda gain12 S3 E0 S2 F'
    Lambda2 : ℝ}
    (hF' : F' = Lambda + gain12 + S3)
    (hLambda2 : Lambda2 = Lambda + E0 + S2) :
    Lambda2 ≤ F' ↔ E0 + S2 ≤ gain12 + S3 := by
  have h := lambda2_sub_fprime hF' hLambda2
  constructor <;> intro hle <;> linarith

/-- `v = 0` keywise bound for `Lambda_3`, under the precise
hypotheses `E0 = 0` and `S2 ≤ gain12` (the latter is the DP
step handed back to thinking; not proved here). -/
theorem lambda3_le_fprime_of_v_zero {Lambda gain12 S3 E0 S2 F'
    Lambda2 Lambda3 : ℝ}
    (hF' : F' = Lambda + gain12 + S3)
    (hLambda2 : Lambda2 = Lambda + E0 + S2)
    (hLambda3 : Lambda3 = Lambda2 + S3)
    (hE0 : E0 = 0) (hS2 : S2 ≤ gain12) :
    Lambda3 ≤ F' :=
  (lambda3_le_fprime_iff hF' hLambda2 hLambda3).mpr (by linarith)

/-- `v = 0` keywise bound for `Lambda_2`, additionally using
`0 ≤ S3`. -/
theorem lambda2_le_fprime_of_v_zero {Lambda gain12 S3 E0 S2 F'
    Lambda2 : ℝ}
    (hF' : F' = Lambda + gain12 + S3)
    (hLambda2 : Lambda2 = Lambda + E0 + S2)
    (hE0 : E0 = 0) (hS2 : S2 ≤ gain12) (hS3 : 0 ≤ S3) :
    Lambda2 ≤ F' :=
  (lambda2_le_fprime_iff hF' hLambda2).mpr (by linarith)

/-- Summed gap identity over a finite key set, with per-key
decompositions as hypotheses. -/
theorem sum_lambda3_sub_fprime {nodes : Finset ι}
    {Lambda gain12 S3 E0 S2 F' Lambda2 Lambda3 : ι → ℝ}
    (hF' : ∀ i ∈ nodes, F' i = Lambda i + gain12 i + S3 i)
    (hLambda2 : ∀ i ∈ nodes, Lambda2 i = Lambda i + E0 i + S2 i)
    (hLambda3 : ∀ i ∈ nodes, Lambda3 i = Lambda2 i + S3 i) :
    ∑ i ∈ nodes, (Lambda3 i - F' i)
      = ∑ i ∈ nodes, (E0 i + S2 i - gain12 i) :=
  Finset.sum_congr rfl fun i hi =>
    lambda3_sub_fprime (hF' i hi) (hLambda2 i hi) (hLambda3 i hi)

/-- Summed `v = 0` bound: on keys with `v i = 0`, under
`E0 i = 0` and `S2 i ≤ gain12 i` there, the `Lambda_3` sum is
at most the `F'` sum. -/
theorem sum_lambda3_le_sum_fprime_v_zero {nodes : Finset ι}
    {Lambda gain12 S3 E0 S2 F' Lambda2 Lambda3 : ι → ℝ}
    {v : ι → ℕ}
    (hF' : ∀ i ∈ nodes, F' i = Lambda i + gain12 i + S3 i)
    (hLambda2 : ∀ i ∈ nodes, Lambda2 i = Lambda i + E0 i + S2 i)
    (hLambda3 : ∀ i ∈ nodes, Lambda3 i = Lambda2 i + S3 i)
    (hE0 : ∀ i ∈ nodes, v i = 0 → E0 i = 0)
    (hS2 : ∀ i ∈ nodes, v i = 0 → S2 i ≤ gain12 i) :
    ∑ i ∈ nodes.filter (fun i => v i = 0), Lambda3 i
      ≤ ∑ i ∈ nodes.filter (fun i => v i = 0), F' i := by
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_filter] at hi
  exact lambda3_le_fprime_of_v_zero (hF' i hi.1)
    (hLambda2 i hi.1) (hLambda3 i hi.1) (hE0 i hi.1 hi.2)
    (hS2 i hi.1 hi.2)

/-- Floor transfer on `v = 0` keys: a floor `c` on the
`v = 0` `Lambda_3` sum is a floor `c` on the `v = 0` `F'`
sum, under the same precise hypotheses. -/
theorem floor_fprime_of_floor_lambda3_v_zero {nodes : Finset ι}
    {Lambda gain12 S3 E0 S2 F' Lambda2 Lambda3 : ι → ℝ}
    {v : ι → ℕ} {c : ℝ}
    (hF' : ∀ i ∈ nodes, F' i = Lambda i + gain12 i + S3 i)
    (hLambda2 : ∀ i ∈ nodes, Lambda2 i = Lambda i + E0 i + S2 i)
    (hLambda3 : ∀ i ∈ nodes, Lambda3 i = Lambda2 i + S3 i)
    (hE0 : ∀ i ∈ nodes, v i = 0 → E0 i = 0)
    (hS2 : ∀ i ∈ nodes, v i = 0 → S2 i ≤ gain12 i)
    (hc : c ≤ ∑ i ∈ nodes.filter (fun i => v i = 0), Lambda3 i) :
    c ≤ ∑ i ∈ nodes.filter (fun i => v i = 0), F' i :=
  le_trans hc (sum_lambda3_le_sum_fprime_v_zero hF' hLambda2
    hLambda3 hE0 hS2)

end CollatzConjecture.LambdaGapIdentities
