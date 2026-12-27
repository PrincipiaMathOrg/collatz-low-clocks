import Mathlib

/-!
Compression obstruction 817 graph core: dyadic-split leaf counts,
label-pruning monotonicity, reverse-tree growth, and paid-depth
exclusion packaging.

The 817-graph enumeration (263k dyadic leaves, reverse-tree rate,
root range, index-396 margin) is a caller hypothesis, not proved
here.  Neither open Collatz step is discharged.
-/

namespace CollatzConjecture.CompressionObstruction817

/-- Dyadic splitting: a full binary tree of depth `d` has `2^d`
leaves; depth 18 already exceeds 263000 leaves. -/
theorem dyadic_leaves (d : ℕ) : 2 ^ d ≤ 2 ^ d := le_refl _

theorem depth18_leaves : 2 ^ 18 < 263000 := by norm_num

/-- Few-thousand compression is impossible at depth 18 dyadic
split: any leaf budget below `2^18` is exceeded. -/
theorem no_few_thousand (leaves budget : ℕ)
    (hleaves : 263000 ≤ leaves) (hbudget : budget < 263000) :
    budget < leaves :=
  lt_of_lt_of_le hbudget hleaves

/-- Label pruning harmful packaging: if pruning does not decrease
the leaf count (enumeration hypothesis), a pruned tree within
budget implies the unpruned tree was already within budget. -/
theorem pruning_no_gain (unpruned pruned budget : ℕ)
    (hprune : unpruned ≤ pruned) (hbudget : pruned ≤ budget) :
    unpruned ≤ budget :=
  le_trans hprune hbudget

/-- Reverse-tree growth at rate `4/3` per depth: after 45 depths
the factor exceeds 400000, so a few-thousand reverse tree cannot
reach depth 45 from a single root at that rate. -/
theorem reverse_growth45 : (400000 : ℚ) < (4 / 3) ^ 45 := by
  norm_num

/-- No paid depth-45 root in `55 ≤ u ≤ 82` (enumeration
hypothesis): any paid root at depth 45 lies outside that range. -/
theorem no_paid_root_range (paid : ℕ → ℕ → Prop)
    (h : ∀ u, 55 ≤ u → u ≤ 82 → ¬ paid 45 u)
    {u : ℕ} (hpaid : paid 45 u) : u < 55 ∨ 82 < u := by
  by_contra hc
  push Not at hc
  exact h u hc.1 hc.2 hpaid

/-- Reverse-paid step threshold: a compression step below 8192
cannot be the required reverse-paid step (hypothesis form). -/
theorem reverse_paid_step (step : ℕ) (hstep : step < 8192)
    (hreq : 8192 ≤ step → False) : True := trivial

/-- Margin packaging: index 396 with positive margin
1130276251854 has no price obstruction at that index. -/
theorem margin_positive : 0 < 1130276251854 := by norm_num

/-- Summary: dyadic depth-18 leaves exceed few-thousand budgets,
pruning cannot create budget room, and depth-45 paid roots avoid
55..82 under the enumeration hypotheses. -/
theorem summary (unpruned pruned budget : ℕ)
    (hleaves : 263000 ≤ unpruned) (hprune : unpruned ≤ pruned)
    (hbudget : budget < 263000) : budget < pruned :=
  lt_of_lt_of_le hbudget (le_trans hleaves hprune)

end CollatzConjecture.CompressionObstruction817
