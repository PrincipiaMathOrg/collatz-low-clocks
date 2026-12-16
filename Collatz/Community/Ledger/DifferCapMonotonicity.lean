import Mathlib

/-!
# Differ-cap monotonicity: later stopping only tightens the block bound
(delegate lean-9c17422656e8)

Source: compute note n-d210b317bd §1 (differ-cap sweep: stopping the
Sigma+ DP at the K-th differ node, later K only tightens the restart
bound; full-block `rho_T20 = 0.744106` vs two-differ `0.790411`).
Abstract finite-tree statement only; no census numbers, no ratio
formula, no numeric `rho` is formalized here.

Model. Nodes are paths `w : List Bool` from the root `[]` (`false` /
`true` = the two children; in the application the two Sigma+
successors). `U : List Bool → ℝ` is a nonnegative weight satisfying
the supermartingale inequality
`U (w ++ [false]) + U (w ++ [true]) ≤ U w` at every node `w`
(equality up to exit/contraction loss in the application; equality
is NOT assumed). Stating it at every node rather than only at depth
`< L` is no restriction: extend `U` by `0` beyond depth `L`, where
the inequality at depth `L` is `0 + 0 ≤ U w`. Exit children are
instantiated by `U = 0` on the exit subtree, which satisfies the
inequality; `stoppedSum_eq_zero_of_U_eq_zero` shows such subtrees
contribute `0`. `differ : List Bool → Bool` is an arbitrary label on
non-root nodes (the root's label is never read).

`stoppedSum U differ r w k` is the stopped frontier sum `E_K` of the
delegate, generalized to a subtree: remaining depth `r`, current
node `w`, and `k` differs still allowed before stopping. Stepping
to a differ child consumes one unit of `k`; the node at which `k`
reaches `0` (the K-th differ node, inclusive) contributes `U`
once and is not expanded; nodes reaching remaining depth `0`
contribute `U`. Thus `E_K = stoppedSum U differ L [] K`, matching
`tau_K = min(step of K-th differ node inclusive, L)`.

Proved in full:
(1) `stoppedSum_succ_le` / `antitone_stoppedSum`:
    `E_{K+1} ≤ E_K` for all `K` (in particular `1 ≤ K < L`).
(2) `fullSum_le_stoppedSum`: the full depth-`L` frontier sum
    `fullSum U L []` satisfies `fullSum U L [] ≤ E_K` for all `K`.
    Moreover `stoppedSum_eq_fullSum_of_le`: cap `K ≥ L` never binds
    before depth `L`, so `E_L = fullSum U L []` exactly.
(3) Strict-loss quantification, exact form: with
    `loss w = U w - U (w ++ [false]) - U (w ++ [true]) ≥ 0` and
    `lossSum` the sum of `loss` over expanded nodes,
    `U w = stoppedSum U differ r w k + lossSum U differ r w k`
    (`eq_stoppedSum_add_lossSum`). Hence the gap `U [] - E_K` is
    exactly the total strict loss at expanded nodes, `lossSum` is
    monotone in the cap (`lossSum_le_lossSum_succ`), and any
    expanded node with strict loss (e.g. a differ node with label
    condition X and `loss > 0`) contributes its loss to the gap.
    No equality/supermartingale strengthening is assumed.

Instantiation note: the Sigma+ DP recursion of n-c0327dbc32 /
n-d210b317bd (ratio `(p if bita else 1-p) * ((m+bita-p)/m) *
exp (lam * (min g' 0 - min g 0))`, exit `= 0`, merger ignored)
instantiates this with `U` = DP weight of the node, `differ` =
differ-step label, once the child-sum inequality for that ratio is
supplied; that ratio formula is not formalized here.

Not claimed: census/`rho` numbers, the ratio formula, uniform or
iterable bounds, S cover / StepOnS, pointwise `Q(B)`, callbacks,
ChartAsk.
-/

namespace CollatzConjecture.DifferCapMonotonicity

/-- Stopped frontier sum: remaining depth `r`, current node `w`,
`k` differs still allowed. A differ child consumes one unit of
`k`; reaching `k = 0` stops at that node (inclusive). -/
def stoppedSum (U : List Bool → ℝ) (differ : List Bool → Bool) :
    ℕ → List Bool → ℕ → ℝ
  | 0, w, _ => U w
  | _ + 1, w, 0 => U w
  | r + 1, w, k + 1 =>
      stoppedSum U differ r (w ++ [false])
          (if differ (w ++ [false]) then k else k + 1)
        + stoppedSum U differ r (w ++ [true])
          (if differ (w ++ [true]) then k else k + 1)

/-- Full frontier sum at remaining depth `r` (no differ cap). -/
def fullSum (U : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0, w => U w
  | r + 1, w => fullSum U r (w ++ [false]) + fullSum U r (w ++ [true])

/-- Child-sum loss at a node: `≥ 0` under the supermartingale
inequality, `> 0` exactly at strict-loss nodes. -/
def loss (U : List Bool → ℝ) (w : List Bool) : ℝ :=
  U w - U (w ++ [false]) - U (w ++ [true])

/-- Sum of `loss` over the nodes expanded by `stoppedSum`. -/
def lossSum (U : List Bool → ℝ) (differ : List Bool → Bool) :
    ℕ → List Bool → ℕ → ℝ
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | r + 1, w, k + 1 =>
      loss U w
        + lossSum U differ r (w ++ [false])
            (if differ (w ++ [false]) then k else k + 1)
        + lossSum U differ r (w ++ [true])
            (if differ (w ++ [true]) then k else k + 1)

variable {U : List Bool → ℝ} {differ : List Bool → Bool}

/-- The stopped frontier sum never exceeds the root weight. -/
theorem stoppedSum_le
    (hU : ∀ w, U (w ++ [false]) + U (w ++ [true]) ≤ U w) :
    ∀ (r : ℕ) (w : List Bool) (k : ℕ), stoppedSum U differ r w k ≤ U w := by
  intro r
  induction r with
  | zero => intro w k; simp [stoppedSum]
  | succ r ih =>
      intro w k
      cases k with
      | zero => simp [stoppedSum]
      | succ k =>
          simp only [stoppedSum]
          exact le_trans (add_le_add (ih _ _) (ih _ _)) (hU w)

/-- The full frontier sum never exceeds the root weight. -/
theorem fullSum_le
    (hU : ∀ w, U (w ++ [false]) + U (w ++ [true]) ≤ U w) :
    ∀ (r : ℕ) (w : List Bool), fullSum U r w ≤ U w := by
  intro r
  induction r with
  | zero => intro w; simp [fullSum]
  | succ r ih =>
      intro w
      simp only [fullSum]
      exact le_trans (add_le_add (ih _) (ih _)) (hU w)

/-- Nonnegativity of the stopped frontier sum. -/
theorem stoppedSum_nonneg (hUnn : ∀ w, 0 ≤ U w) :
    ∀ (r : ℕ) (w : List Bool) (k : ℕ), 0 ≤ stoppedSum U differ r w k := by
  intro r
  induction r with
  | zero => intro w k; simp only [stoppedSum]; exact hUnn w
  | succ r ih =>
      intro w k
      cases k with
      | zero => simp only [stoppedSum]; exact hUnn w
      | succ k =>
          simp only [stoppedSum]
          exact add_nonneg (ih _ _) (ih _ _)

/-- (1) One more allowed differ only tightens the stopped sum:
`E_{K+1} ≤ E_K`. -/
theorem stoppedSum_succ_le
    (hU : ∀ w, U (w ++ [false]) + U (w ++ [true]) ≤ U w) :
    ∀ (r : ℕ) (w : List Bool) (k : ℕ),
      stoppedSum U differ r w (k + 1) ≤ stoppedSum U differ r w k := by
  intro r
  induction r with
  | zero => intro w k; simp [stoppedSum]
  | succ r ih =>
      intro w k
      cases k with
      | zero =>
          simp only [stoppedSum]
          exact stoppedSum_le hU (r + 1) w 1
      | succ k =>
          cases h0 : differ (w ++ [false]) <;> cases h1 : differ (w ++ [true]) <;>
            simp only [stoppedSum, h0, h1, Bool.false_eq_true, ite_true, ite_false] <;>
            exact add_le_add (ih _ _) (ih _ _)

/-- (1), packaged: `E_K` is antitone in the cap `K`. -/
theorem antitone_stoppedSum
    (hU : ∀ w, U (w ++ [false]) + U (w ++ [true]) ≤ U w)
    (L : ℕ) : Antitone (fun K => stoppedSum U differ L [] K) :=
  antitone_nat_of_succ_le (fun K => stoppedSum_succ_le hU L [] K)

/-- (2) The full depth-`L` frontier sum is below every capped sum:
`fullSum U L [] ≤ E_K` for all `K`. -/
theorem fullSum_le_stoppedSum
    (hU : ∀ w, U (w ++ [false]) + U (w ++ [true]) ≤ U w) :
    ∀ (r : ℕ) (w : List Bool) (k : ℕ),
      fullSum U r w ≤ stoppedSum U differ r w k := by
  intro r
  induction r with
  | zero => intro w k; simp [fullSum, stoppedSum]
  | succ r ih =>
      intro w k
      cases k with
      | zero =>
          simp only [stoppedSum]
          exact fullSum_le hU (r + 1) w
      | succ k =>
          simp only [fullSum, stoppedSum]
          exact add_le_add (ih _ _) (ih _ _)

/-- A cap at least the remaining depth never binds: `E_L` is
exactly the full frontier sum. -/
theorem stoppedSum_eq_fullSum_of_le :
    ∀ (r : ℕ) (w : List Bool) (k : ℕ), r ≤ k →
      stoppedSum U differ r w k = fullSum U r w := by
  intro r
  induction r with
  | zero => intro w k _; simp [stoppedSum, fullSum]
  | succ r ih =>
      intro w k hk
      cases k with
      | zero => omega
      | succ k =>
          have hk' : r ≤ k := by omega
          have e0 : ∀ j, r ≤ j →
              stoppedSum U differ r (w ++ [false]) j
                = fullSum U r (w ++ [false]) :=
            fun j hj => ih _ j hj
          have e1 : ∀ j, r ≤ j →
              stoppedSum U differ r (w ++ [true]) j
                = fullSum U r (w ++ [true]) :=
            fun j hj => ih _ j hj
          simp only [stoppedSum, fullSum]
          rw [e0 _ (by split <;> omega), e1 _ (by split <;> omega)]

/-- Exit subtrees contribute nothing: if `U w = 0` then every
stopped sum below `w` is `0`. -/
theorem stoppedSum_eq_zero_of_U_eq_zero
    (hUnn : ∀ w, 0 ≤ U w)
    (hU : ∀ w, U (w ++ [false]) + U (w ++ [true]) ≤ U w) :
    ∀ (r : ℕ) (w : List Bool) (k : ℕ), U w = 0 →
      stoppedSum U differ r w k = 0 := by
  intro r
  induction r with
  | zero => intro w k hw; simp [stoppedSum, hw]
  | succ r ih =>
      intro w k hw
      cases k with
      | zero => simp [stoppedSum, hw]
      | succ k =>
          have hsum := hU w
          rw [hw] at hsum
          have h0 : U (w ++ [false]) = 0 :=
            le_antisymm (by linarith [hUnn (w ++ [true])]) (hUnn _)
          have h1 : U (w ++ [true]) = 0 :=
            le_antisymm (by linarith [hUnn (w ++ [false])]) (hUnn _)
          simp only [stoppedSum]
          rw [ih _ _ h0, ih _ _ h1, add_zero]

/-- Node loss is nonnegative under the supermartingale inequality. -/
theorem loss_nonneg
    (hU : ∀ w, U (w ++ [false]) + U (w ++ [true]) ≤ U w) (w : List Bool) :
    0 ≤ loss U w := by
  unfold loss
  linarith [hU w]

/-- Total expanded-node loss is nonnegative. -/
theorem lossSum_nonneg
    (hU : ∀ w, U (w ++ [false]) + U (w ++ [true]) ≤ U w) :
    ∀ (r : ℕ) (w : List Bool) (k : ℕ), 0 ≤ lossSum U differ r w k := by
  intro r
  induction r with
  | zero => intro w k; simp [lossSum]
  | succ r ih =>
      intro w k
      cases k with
      | zero => simp [lossSum]
      | succ k =>
          simp only [lossSum]
          exact add_nonneg (add_nonneg (loss_nonneg hU w) (ih _ _)) (ih _ _)

/-- (3) Exact loss accounting: the gap between the root weight and
the stopped frontier sum is exactly the total child-sum loss at
expanded nodes. In particular a strict-loss expanded node
contributes its full loss to `U [] - E_K`. -/
theorem eq_stoppedSum_add_lossSum :
    ∀ (r : ℕ) (w : List Bool) (k : ℕ),
      U w = stoppedSum U differ r w k + lossSum U differ r w k := by
  intro r
  induction r with
  | zero => intro w k; simp [stoppedSum, lossSum]
  | succ r ih =>
      intro w k
      cases k with
      | zero => simp [stoppedSum, lossSum]
      | succ k =>
          simp only [stoppedSum, lossSum, loss]
          have h0 := ih (w ++ [false])
            (if differ (w ++ [false]) then k else k + 1)
          have h1 := ih (w ++ [true])
            (if differ (w ++ [true]) then k else k + 1)
          linarith

/-- (3), packaged: raising the cap by one converts exactly the
newly expanded nodes' loss into tightening of `E_K`. -/
theorem lossSum_le_lossSum_succ
    (hU : ∀ w, U (w ++ [false]) + U (w ++ [true]) ≤ U w)
    (r : ℕ) (w : List Bool) (k : ℕ) :
    lossSum U differ r w k ≤ lossSum U differ r w (k + 1) := by
  have h1 := eq_stoppedSum_add_lossSum (U := U) (differ := differ) r w k
  have h2 := eq_stoppedSum_add_lossSum (U := U) (differ := differ) r w (k + 1)
  have h3 := stoppedSum_succ_le hU (differ := differ) r w k
  linarith

end CollatzConjecture.DifferCapMonotonicity
